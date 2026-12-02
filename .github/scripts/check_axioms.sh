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

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# The program checks the declarations of the one module that it imports. Two modules can declare one
# theorem name, and an environment with both modules keeps only the first proof.
cat > "$work/check.lean" <<'LEAN'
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

find ThresholdLeanXmss.lean ThresholdLeanXmss ThresholdLeanXmssTest -name '*.lean' | sort |
  sed 's/\.lean$//; s#/#.#g' > "$work/modules"
while read -r module; do
  { echo "import $module"; echo "import Lean.Elab.Command"; sed "s/MODULE/$module/g" "$work/check.lean"; } \
    > "$work/$module.lean"
done < "$work/modules"

# `lake env` gives the search path one time, and each module has its own Lean process.
sed "s#.*#$work/&.lean#" "$work/modules" | lake env xargs -P "$(nproc)" -n 1 lean
echo "$(wc -l < "$work/modules") modules have no other axiom"
