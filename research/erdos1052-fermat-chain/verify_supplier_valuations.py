"""Exact and one-sided finite checks for the source budget at z=65537."""
from ast import literal_eval
from math import isqrt
from pathlib import Path
import re

Z=65537
B=64_000_000_000
LO=40423
HI=17_000_000
SOURCE=Path(__file__).resolve().parents[2]/'reductions'/'Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean'

WINDOW = [63463, 131071, 155383, 262147, 524287, 1015423, 1048573, 4194271, 8123383, 8662657, 16777183, 17325313, 33554167, 67108351, 116916223, 116917561, 277205023, 536866807, 554410111, 636452863, 1073733343, 1073758207, 1108813087, 2079620083, 2147477503, 2147483647, 3741361951, 4295032831, 4930645087, 5091590143, 7482616927, 7482723967, 15454180087, 16110701317, 16636960663, 17180131327, 28983805951, 33273350167, 34360131583, 34360786951, 39444906847, 59860992511, 61816720351]

def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

def possible_prime(n):
    # Only a *failure* is used to certify a composite. An extra pseudoprime
    # could retain a triple, never eliminate a genuine triple.
    return n>2 and n%2==1 and pow(2,n-1,n)==1

def partner(x):
    return LO<=x<HI and (x%3!=2 or x<8_500_000) and prime(x)

def extra_candidates(y):
    if y%3==1:
        pairs=[(y,2,True),(y,8,True),(2*y-1,2,possible_prime(2*y-1)),
               (4*y-3,2,possible_prime(2*y-1) and possible_prime(4*y-3))]
    else:
        pairs=[(y,1,True),(y,4,True),(4*y-1,2,possible_prime(4*y-1))]
    return {(r,j) for r,j,allowed in pairs
            if allowed and (p:=2*Z*j*r-1)<=B and possible_prime(p)}

def main():
    if SOURCE.is_file():
        assert WINDOW==literal_eval(re.search(r'let opts : List ℕ := (\[[^\]]+\])',SOURCE.read_text())[1])
    W=WINDOW
    assert len(W)==43
    rows=[]
    for p in W:
        m=p+1; e=0
        while m%Z==0:
            e+=1
            m//=Z
        if e: rows.append((p,e))
    assert rows==[(262147,1),(1073758207,1),(2079620083,1),(4295032831,1),(17180131327,1),(34360786951,2)]
    print('window valuations',rows,'total',sum(e for p,e in rows))
    exceptions=sorted(x for r in range(1,Z) if partner(x:=pow(r,Z,Z*Z)))
    assert len(exceptions)==21 and exceptions[0]==2168671
    assert not any(LO<=pow(r,Z*Z,Z**3)<HI for r in range(1,Z))
    print('quadratic-lift prime partners',exceptions,'cubic-lift partners',0)
    assert (B+1)//(2*Z)==488273 and 488273//(LO-1)==12
    assert (B+1)//(16*Z)==61034
    assert (B+1+4*Z)//(16*Z)==61034
    max_hits=0
    for y in range(LO,61035,2):
        if not prime(y):continue
        hits=extra_candidates(y)
        # The source 4y-3 itself spends the simple target 2y-1.
        incompatible=y%3==1 and (2*y-1,2) in hits and (4*y-3,2) in hits
        max_hits=max(max_hits,len(hits)-incompatible)
    assert max_hits==2
    print('max compatible extra donors at an admissible triple threshold',max_hits)
    # Exact binary valuation two in f forces order eight for a cross divisor.
    roots=[r for r in range(1,Z) if pow(r,4,Z)==Z-1]
    assert roots==[16,4096,61441,65521]
    lifted=[pow(r,Z,Z*Z) for r in roots]
    assert lifted==[262164,201333760,4093764609,4294836205]
    assert all(pow(r,4,Z*Z)==Z*Z-1 and not partner(r) for r in lifted)
    bounds={}
    for r in roots:
        for y in range(r,488274,Z):
            if not partner(y):continue
            bounds[y]=len(extra_candidates(y))
    assert bounds=={61441:0,65521:1,331781:0}
    print('quartic roots, square lifts, small extra-supplier bounds',roots,lifted,bounds)
    # If y divides the binary component at index 4 then y is 1 mod 64.
    possible=[y for y in range(1+64*((LO-1+63)//64),HI,64)
              if y%3!=0 and (y%3!=2 or y<8_500_000)]
    assert len(possible)==132391 and all(pow(2,y-1,y*y)!=1 for y in possible)
    print('base-2 non-Wieferich checks',len(possible))
if __name__=='__main__':main()
