"""Audit every explicit top-level theorem, including nested namespaces."""
from pathlib import Path
import re, sys

def all_theorems():
    for path in sorted(Path('PS').glob('*.lean')):
        src = path.read_text()
        declared = re.findall(r'^theorem (\S+)', src, re.M)
        assert declared, path
        assert len(re.findall(r'^\s*(?:@\[[^\n]+\]\s*)?(?:(?:private|protected|noncomputable)\s+)?(?:theorem|lemma)\s+', src, re.M)) == len(declared), path
        stack, seen = [], []
        for line in src.splitlines():
            if m := re.fullmatch(r'namespace (\S+)\s*', line):
                stack.append((m[1], True))
            elif m := re.fullmatch(r'(?:noncomputable )?section(?: (\S+))?\s*', line):
                stack.append((m[1], False))
            elif m := re.fullmatch(r'end(?: (\S+))?\s*', line):
                assert stack and (not m[1] or m[1] == stack[-1][0]), (path, line, stack)
                stack.pop()
            elif m := re.match(r'^theorem (\S+)', line):
                ns = '.'.join(name for name, namespace in stack if namespace)
                assert ns, (path, line)
                seen.append(m[1])
                yield ns+'.'+m[1]
        assert declared == seen, (path, stack)

if __name__ == '__main__':
    commands=['import PS']+['#print axioms '+n for n in all_theorems()]
    Path(sys.argv[1] if len(sys.argv)>1 else 'Audit.lean').write_text('\n'.join(commands)+'\n')
