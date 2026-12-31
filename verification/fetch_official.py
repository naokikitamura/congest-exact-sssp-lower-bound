"""Fetch only the public pinned definitions; do not send proof data."""
import hashlib, pathlib, subprocess, re, json
from concurrent.futures import ThreadPoolExecutor
P=pathlib.Path(__file__).resolve().parents[1]
snapshot='https://raw.githubusercontent.com/prove2me/formalpedia/919d330fa98a790175cff0dde487f3b2602b875f/envs/0df444a/'
def fetch(url):
    if not url.startswith(snapshot):raise ValueError(url)
    return subprocess.check_output(['curl','--proto','=https','-fsSL','--max-time','15',url])
def body(b):
    return b[re.search(rb'^import ',b,re.M).start():].rstrip(b'\n')+b'\n'
def check(rec):
    src=fetch(rec['url'])
    assert hashlib.sha256(src).hexdigest()==rec['sha256']
    normalized=re.sub(rb'^import Definitions\.hex_[a-f0-9]{2}\.hex_[a-f0-9]{2}\.',b'import Definitions.',body(src),flags=re.M)
    local=(P/rec['local']).read_bytes()
    assert normalized==body(local)
    assert hashlib.sha256(local).hexdigest()==rec['local_sha256']
    return f"PASS {rec['local']} upstream SHA-256 {rec['sha256']}; normalized body identical"
with ThreadPoolExecutor(max_workers=4) as pool:
    print('\n'.join(pool.map(check,json.loads((P/'reference/hashes.json').read_text()).values())))
stub=fetch(snapshot+'Theorems/hex_4b/hex_26/Thm_TCS500_Atlas_TCS6555.lean')
assert hashlib.sha256(stub).hexdigest()=='aa802abf1024cc08a309a7e88e7b8ea1417ea00f03d52464320707581297e921'
assert re.search(rb'theorem\s+TCS500\.Atlas\.TCS6555\s*:\s*AtlasA\.TCS6555\b',stub)
print('PASS public pinned target stub has positive type AtlasA.TCS6555; SHA-256 aa802abf1024cc08a309a7e88e7b8ea1417ea00f03d52464320707581297e921. Stub was read only as text and never used in the proof.')
