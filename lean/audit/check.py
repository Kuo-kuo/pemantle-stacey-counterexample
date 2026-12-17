"""Check source coverage, named dependency reports and the complete safe union."""
from pathlib import Path
import re
import sys
from names import all_theorems

if not __debug__:
    raise SystemExit("Run Python with assertions enabled.")
out = Path(sys.argv[1] if len(sys.argv) > 1 else 'logs')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
theorems = list(all_theorems())
submission = Path('../Submission.lean')
exports = re.findall(r'^theorem (\S+)', submission.read_text(), re.M)
assert len(exports) == 2 and len(set(theorems)) == len(theorems) > 0
modules = {'PS.' + p.stem for p in Path('PS').glob('*.lean')} | {'PS', 'Submission'}
for path in [submission] + sorted(Path('.').glob('*.lean')) + sorted(Path('PS').glob('*.lean')) + sorted(Path('audit').glob('*.lean')):
    src = path.read_text()
    assert not re.search(r'\b(?:sorry|admit|axioms?Decl|sorryAx|native_decide|implemented_by|extern)\b', src), path
    assert not re.search(r'^\s*(?:(?:private|protected)\s+)?(?:unsafe|axiom|axioms)\s+', src, re.M), path
    assert not re.search(r'[\u4e00-\u9fff]', src), path

def check_report(file, expected):
    text = (out / file).read_text()
    entries = re.findall(r"'(\S+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", text)
    assert len(entries) == len(expected), (file, len(entries), len(expected))
    assert {x for x, _ in entries} == set(expected), file
    for name, raw in entries:
        assert set(raw.replace(',', ' ').split()) <= allowed, (name, raw)

check_report('axioms.log', theorems)
check_report('submission.log', exports)
kernel = (out / 'kernel.log').read_text()
found = set(re.findall(r'^module (\S+) \d+$', kernel, re.M))
assert found == modules, found ^ modules
union = re.search(r'Safe axiom union #\[([^\]]*)\]', kernel)
assert union and set(union[1].replace(',', ' ').split()) == allowed
assert 'Build completed successfully' in (out / 'build.log').read_text()
for file in ['statement.log', 'scope.log', 'build.log', 'axioms.log', 'submission.log', 'kernel.log']:
    raw = (out / file).read_text()
    assert raw and not re.search(r'\berror:|sorryAx|declaration uses .sorry.', raw), file
print(f'PASS  {len(theorems)} named library theorems and {len(exports)} submission theorems')
print('PASS  ' + re.search(r'^Checked .*$', kernel, re.M)[0])
print('PASS  proof dependencies confined to Classical.choice, Quot.sound, propext')
print('PASS  Lean source scan, module coverage, statement and scope reports')
