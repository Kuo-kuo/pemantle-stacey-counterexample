"""Install hash-locked dependency archives for this Lean project, without git clones."""
from pathlib import Path
import json, hashlib, tempfile, subprocess, os

root=Path(__file__).resolve().parents[1]
dest=root/'.lake'/'packages'
dest.mkdir(parents=True,exist_ok=True)
for name,url,checksum in json.loads((root/'dependencies.lock.json').read_text()):
    final=dest/name
    flag=final/'.ps-archive-sha256'
    if final.exists():
        if flag.exists() and flag.read_text().strip()==checksum:
            continue
        raise SystemExit(f'{final} already exists without matching provenance. Use a fresh checkout.')
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        archive=Path(tmp)/'pkg.tar.gz'
        subprocess.run(['curl','-fsSL','--retry','2',url,'-o',str(archive)],check=True)
        if hashlib.sha256(archive.read_bytes()).hexdigest()!=checksum:
            raise SystemExit(f'archive checksum mismatch for {name}')
        temp=Path(tmp)/name
        temp.mkdir()
        subprocess.run(['tar','xzf',str(archive),'--strip-components=1','-C',str(temp)],check=True)
        (temp/'.ps-archive-sha256').write_text(checksum+'\n')
        os.rename(temp,final)
    print('Installed',name,flush=True)
