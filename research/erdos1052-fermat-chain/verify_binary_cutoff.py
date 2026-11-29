"""Verify the finite cutoff on a nonsquarefree binary component in the low branch."""
from math import gcd

z=65537
left=23877647873
right=715668470267111297
assert gcd(left,right)==1
for d in (left,right):
    assert d%3==2 and gcd(d,2*5*z)==1 and pow(2,208,d)==d-1

# At five, the existing upstream primality certificate for 44479210368001
# can be verified independently from its p-1 factors.
p=44479210368001
assert p-1==2**10*3*5**3*19*6096383
assert all(6096383%d for d in range(2,2470))
assert pow(13,p-1,p)==1 and all(pow(13,(p-1)//d,p)!=1 for d in (2,3,5,19,6096383))
assert 2**80+1==z*414721*p and (p+1)%61==0

cap=336211952
pairs=0
match=[]
for u in range(1,cap//(16*40423)+1,2):
    if gcd(u,195)!=1: continue
    low=1+192*((40423-1+191)//192)
    high=min(17000000,cap//(16*u)+1)
    for y in range(low,high,192):
        pairs+=1
        if pow(2,16*u,y)==y-1: match.append((16*y*u,y,u))
assert pairs==186248 and match==[(cap,110017,191)]
print(pairs,match)
