#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
command -v lake >/dev/null || { echo "install the pinned Lean toolchain with elan first" >&2; exit 127; }
OUT="$(mktemp -d)"
lake --version | tee "$OUT"/toolchain.log
lake build 2>&1 | tee "$OUT"/build.log
lake env lean LikelyAllowed/Audit.lean 2>&1 | tee "$OUT"/audit.out
OUT="$OUT" python3 - <<'PY'
import os,pathlib,re
root=pathlib.Path('.')
expected=set(re.findall(r'^#print axioms (\S+)',(root/'LikelyAllowed/Audit.lean').read_text(),re.M))
audit=pathlib.Path(os.environ['OUT'],'audit.out').read_text()
seen={}
for match in re.finditer(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",audit,re.M):
    seen[match[1]]={x.strip() for x in (match[2] or '').split(',') if x.strip()}
assert expected==set(seen), (expected-set(seen),set(seen)-expected)
allowed={'propext','Classical.choice','Quot.sound'}
assert all(a<=allowed for a in seen.values()),seen
print(f'PASS: {len(seen)} declarations audited; only permitted axioms')
PY
