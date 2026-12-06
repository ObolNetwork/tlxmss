#!/usr/bin/env python3
"""Check the imports of each Lean file of `formal/` against the library roots.

  python3 -I .github/scripts/check_imports.py

Run it after `lake build`, from any directory.

Lean parses the header of each file, so an import that spans lines or follows a comment is checked too.

It fails, and prints each bad import, if one of these rules does not hold.

* The library code imports no module of a `Proofs` folder, so a proof cannot change a definition.
* The DKG can import the signing library. The signing library cannot import the DKG.
* Only tests import tests.
"""
import json
import pathlib
import subprocess

FORMAL = pathlib.Path(__file__).resolve().parents[2] / 'formal'
SIGNING = 'ThresholdLeanXmss'
DKG = 'ThresholdLeanXmssDkg'
TESTS = 'ThresholdLeanXmssTest'
ROOTS = (SIGNING, DKG, TESTS)
ALLOWED = {(DKG, SIGNING), (TESTS, SIGNING), (TESTS, DKG)}


def place(module):
    """The root of a module and whether it is a proof module, or `None` outside the roots."""
    parts = module.split('.')
    if parts[0] not in ROOTS:
        return None
    return parts[0], parts[0] != TESTS and parts[1:2] == ['Proofs']


files = sorted(str(p.relative_to(FORMAL)) for root in ROOTS
               for p in [FORMAL / (root + '.lean'), *(FORMAL / root).rglob('*.lean')] if p.exists())
out = subprocess.run(['lake', 'env', 'lean', '--deps-json', *files], cwd=FORMAL, capture_output=True, text=True,
                     check=True)
entries = json.loads(out.stdout)['imports']
assert len(entries) == len(files)

bad = []
for file, entry in zip(files, entries):
    assert not entry['errors'], (file, entry['errors'])
    root, proof = place(file[:-len('.lean')].replace('/', '.'))
    for module in (i['module'] for i in entry['result']['imports']):
        other = place(module)
        if root != TESTS and not proof and 'Proofs' in module.split('.'):
            bad.append(f'{file}: library code imports the proof module {module}')
        if other and other[0] != root and (root, other[0]) not in ALLOWED:
            bad.append(f'{file}: imports {module} across the roots')
print('\n'.join(bad))
raise SystemExit(1 if bad else 0)
