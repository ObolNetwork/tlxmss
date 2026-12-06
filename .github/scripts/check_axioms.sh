#!/usr/bin/env bash
# Checks the axioms of each declaration of `formal/`.
#
#   .github/scripts/check_axioms.sh
#
# Run it after `lake build` and `lake build ThresholdLeanXmssTest`, from any directory.
#
# A declaration passes only if it depends on no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
# Lean collects the axioms through each dependency, as `#print axioms` does. So a `sorry`, an `axiom` or a
# `native_decide` fails the check, also in a lemma of a dependency that a declaration uses.
# The modules come from the file tree. So a new theorem needs no change here, and a file that no build
# compiled fails the check.
set -euo pipefail
cd "$(dirname "$0")/../../formal"

# Separate environments preserve declarations with the same name in independent modules.
# `import all` includes the private declarations in modules that use the module system.
check_module() {
  local kind=$1 module=$2
  {
    if [[ "$kind" == module ]]; then
      echo "module"
      echo "import all $module"
      echo "public meta import Lean.Elab.Command"
    else
      echo "import $module"
      echo "import Lean.Elab.Command"
    fi
    sed "s/MODULE/$module/g" <<'LEAN'
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let some index := env.getModuleIdx? `MODULE | throwError "the module MODULE is not imported"
  let names := env.constants.fold (init := #[]) fun names name _ =>
    if env.getModuleIdxFor? name == some index then names.push name else names
  let mut bad := #[]
  for name in names do
    for used in ← collectAxioms name do
      unless allowed.contains used do bad := bad.push m!"{name} depends on {used}"
  unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"
LEAN
  } | lean --stdin
}
export -f check_module
mapfile -t files < <(
  find ThresholdLeanXmss.lean ThresholdLeanXmss ThresholdLeanXmssDkg.lean ThresholdLeanXmssDkg \
    ThresholdLeanXmssTest -name '*.lean' | sort
)
# Lean parses the module header. A legacy file can be imported only by a legacy checker.
lake env lean --deps-json "${files[@]}" |
  python3 -I -c '
import json, sys
for path, entry in zip(sys.argv[1:], json.load(sys.stdin)["imports"], strict=True):
    if entry["errors"]:
        raise ValueError((path, entry["errors"]))
    kind = "module" if entry["result"]["isModule"] else "legacy"
    print(kind, path.removesuffix(".lean").replace("/", "."))
' "${files[@]}" |
  lake env xargs -P "$(nproc)" -n 2 bash -eu -o pipefail -c 'check_module "$1" "$2"' _
echo "${#files[@]} modules have no other axiom"
