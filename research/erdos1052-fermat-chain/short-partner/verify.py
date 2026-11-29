"""Verify partner contradiction paths and primality certificates, without GNU factor."""
from collections import Counter
from csv import DictReader
from gzip import open as gzopen
from json import load
from math import gcd, isqrt, prod
from pathlib import Path

ROOT=Path(__file__).resolve().parent
P=116917561
CORE={3,5,7,19,31,223,607,3967,7933,19423}
SPENT={3:5,5:19,7:223,19:607,31:3967,607:19423,3967:7933,223:P,262147:P}

def read(name):
    with gzopen(ROOT/name,'rt') as stream:
        return load(stream)

def small_primes(bound):
    flags=bytearray([1])*(bound+1)
    flags[0:2]=bytes(2)
    for d in range(2,isqrt(bound)+1):
        if flags[d]:
            flags[d*d::d]=bytes((bound-d*d)//d+1)
    return flags

def check_lucas(entries,threshold=1_000_000):
    small=small_primes(threshold)
    proven=set()
    def prime(q):
        return bool(small[q]) if 0<=q<len(small) else q in proven
    for p,a,*pairs in entries:
        assert p>threshold and p not in proven
        assert len({q for q,e in pairs})==len(pairs) and all(e>0 and prime(q) for q,e in pairs)
        assert prod(q**e for q,e in pairs)==p-1 and pow(a,p-1,p)==1
        assert all(pow(a,(p-1)//q,p)!=1 for q,e in pairs)
        proven.add(p)
    return prime

def check_coverage():
    """Build a superset of every arithmetically possible partner from scratch."""
    upper=17_000_000
    primes=small_primes(upper-1)
    live=primes.copy()
    live[:40423]=bytes(40423)
    first=8_500_000+(2-8_500_000)%3
    live[first::3]=bytes(len(live[first::3]))
    assert primes[30097] and (262147**4+1)%30097==0 and 30097<40423
    def sieving_prime(q):
        if q in (65537,P): return False
        bad=q%3==2 or (q<49468 and q not in CORE) or any(q!=p and (q+1)%r==0 for r,p in SPENT.items())
        return bad and (primes[q] if q<upper else all(q%v for v in range(3,isqrt(q)+1,2)))
    def strike(q,e):
        # For soundness it suffices that each deleted residue has e-th power -1.
        for a in range(2,q):
            r=pow(a,(q-1)//(2*e),q)
            if pow(r,e,q)==q-1 and (e==4 or pow(r,8,q)!=1): break
        else: raise ValueError((q,e))
        step=r*r%q
        assert pow(step,e,q)==1
        for _ in range(e):
            if r<upper:
                live[r::q]=bytes((upper-1-r)//q+1)
            r=step*r%q
    assert sum(live)==827002
    for q in range(17,1_000_001,8):
        if sieving_prime(q): strike(q,4)
    assert sum(live)==187782
    for q in range(29865,50_000_001,29864):
        if sieving_prime(q): strike(q,14932)
    assert sum(live)==105166
    survivors={y for y in range(40423,upper,2) if live[y] and pow(y,(P-1)//2,P)==P-1}
    assert len(survivors)==52595
    return survivors

def verify(rows,ys,prime):
    assert [r[0] for r in rows]==sorted(ys)
    for y,why,*path in rows:
        assert path, (y,why)
        source=0
        shift=y**4+1
        for q in path[:-1]:
            assert q not in (2,y,65537) and prime(q) and shift%q==0
            source=q
            shift=q+1
        q=path[-1]
        assert q>1 and shift%q==0
        if why=='r':
            assert q%3==2 and gcd(q,2*5*y*65537)==1
            continue
        assert q not in (2,y,65537) and prime(q)
        if why=='g':
            assert q<49468 and q not in CORE
        elif why=='s':
            assert q in SPENT and source!=SPENT[q]
        else:
            raise AssertionError((y,why,path))
    print('verified',len(rows),'classes',dict(Counter(r[1] for r in rows)),
          'edges',dict(Counter(len(r)-2 for r in rows)), flush=True)

def verify_small_order():
    with (ROOT/'small-lucas.json').open() as stream:
        data=load(stream)
    nodes=[[int(p),row['base'],*row['factors']] for p,row in data.items()]
    prime=check_lucas(sorted(nodes),99)
    assert prime(P) and P-1==8*135*29*3733
    u=59226386
    assert pow(u,15660,P)==P-1 and pow(u,31320,P)==1
    assert all(pow(u,31320//q,P)!=1 for q in (2,3,5,29))
    root=u
    orbit={}
    for i in range(15660):
        if 40423<=root<17000000 and (root%3!=2 or root<8500000): orbit[i]=root
        root=root*u*u%P
    assert root==u and len(orbit)==1925
    possible=set()
    with (ROOT/'small-orbit.tsv').open() as stream:
        for row in DictReader(stream,delimiter='\t'):
            i=int(row['index']); y=int(row['residue']); d=int(row['proper_divisor_or_zero_if_prime'])
            assert orbit.pop(i)==y
            if d:
                assert 1<d<y and y%d==0
            else:
                assert all(y%t for t in range(2,isqrt(y)+1))
                possible.add(y)
    assert not orbit and len(possible)==110
    codes={'residue':'r','gap':'g','spent':'s'}
    rows=[]
    with (ROOT/'small-paths.tsv').open() as stream:
        for row in DictReader(stream,delimiter='\t'):
            assert int(row['exponent'])==4
            rows.append([int(row['y']),codes[row['terminal_obstruction']],*map(int,row['ordinary_chain_then_terminal'].split(','))])
    verify(sorted(rows),possible,prime)


def main():
    if not __debug__:
        raise RuntimeError("Run this verifier with standard Python assertion checking enabled.")
    verify_small_order()
    survivors = check_coverage()
    first = read("paths-a.json.gz")
    second = read("paths-b.json.gz")
    subset = {r[0] for r in first}
    assert len(first) == len(subset) == 31022 and subset <= survivors
    prime = check_lucas(read("lucas.json.gz"))
    verify(first, subset, prime)
    verify(second, survivors - subset, prime)

if __name__ == "__main__":
    main()
