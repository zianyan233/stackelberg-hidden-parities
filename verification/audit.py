#!/usr/bin/env python3
"""Fail closed if a theorem is not checked or a nonstandard axiom appears."""
import re
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O; checks are assertions.")
root = Path(__file__).resolve().parents[1] / "lean"
sources = sorted((root / "HiddenParity").glob("*.lean"))
assert len(sources) == 6
proofs = set()
for p in sources:
    text = p.read_text()
    forbidden = r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|partial|opaque|set_option)\b"
    assert not re.search(forbidden, text), p
    proofs.update("Hidden." + n for n in re.findall(r"^(?:@\[simp\] )?theorem (\w+)", text, re.M))
assert len(proofs) == 71
driver = (root / "HiddenParity.lean").read_text()
assert set(re.findall(r"^#print axioms (\S+)$", driver, re.M)) == proofs
assert not re.search(forbidden, driver)
log = Path(sys.argv[1]).read_text()
seen = {}
for name, deps in re.findall(r"'(Hidden\.\w+)' depends on axioms: \[([^\]]*)\]", log):
    assert name not in seen, name
    actual = {x.strip() for x in deps.split(",") if x.strip()}
    assert actual <= {"propext", "Classical.choice", "Quot.sound"}, (name, actual)
    seen[name] = actual
assert set(seen) == proofs, sorted(proofs ^ set(seen))
for name in ("Hidden.lower_bound", "Hidden.no_polynomial"):
    print(name, sorted(seen[name]))
print(f"{len(seen)} theorems checked; only standard axioms.")
