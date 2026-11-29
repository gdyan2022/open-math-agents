# The contribution of large ordinary primes to the exponent of 65537

The valuation budget and the squarefreeness result below are mathematical arguments with replayable integer checks. The exclusion of 13 from the odd multiplier has a separate Lean proof in [BinaryMultiplierThirteen.lean](BinaryMultiplierThirteen.lean). The underlying index-four hypotheses and their checked structural consequences are stated in [#104827](https://github.com/lefttosolve2/open-math-agents/pull/104827).

Write z=65537, B=64000000000, E=v_z(n), f=v_y(n), and u=v_z(f). Assume the actual low-index rank-two 7933/19423 branch. The only repeated odd primes are z and y, y is in [40423,17000000), and y≡2 mod 3 implies y<8500000. The ten simple core primes and their gap through 49467 are in force, a=v₂(n) is 16 times an odd integer, f is even, and v_z(2^a+1)=1. Use the 43-element window and the leaf property from Partner.sourceWindowConstraints in [the merged reduction #44980](https://github.com/lefttosolve2/open-math-agents/pull/44980). Ordinary means an odd prime of multiplicity one in n. Define

    T = Σ v_z(p+1), over the ordinary prime divisors p>B of n.

Then E≤T+u+11. If u is even, this improves to E≤T+u+10. In particular if z does not divide f, then T≥E−10. If additionally 8192 divides E, at least 8182 copies of z come from the shifts of ordinary primes greater than 64 billion. This is a sum of valuations; a single shift can contribute several copies.

## The y component

For an integer y prime to z let w=v_z(y^(z−1)−1). If z divides y^f+1, then v_z(y^f+1)=w+u. Indeed, the order d of y modulo z divides z−1 and 2f, and z does not divide y^f−1. Apply LTE to y^d−1 raised to the multiples (z−1)/d and 2f/d. Otherwise v_z(y^f+1)=0. The cross valuation v_z(y^f+1) is even by FermatCrossValuation7933.cross. The hypotheses used there are exact rank two, y≥25000, the even exponent f, z≡2 mod 3, ordinary core membership, the simple-prime gap and the residue 1 modulo 3 of large ordinary primes.

For j=2,3 the roots of X^(z−1)=1 modulo z^j among units are exactly the residues r^(z^(j−1)) for 1≤r≤65536. Raising congruences of units modulo z to the z-th power increases their precision by one power of z by the binomial theorem. For a root Y with Y≡r modulo z this gives r^(z^(j−1))≡Y^(z^(j−1))≡Y modulo z^j. The last congruence follows because z−1 divides z^(j−1)−1. Euler's theorem also directly verifies that each displayed lift is a root.

No cubic lift lies in the full integer interval for y. Exactly 21 quadratic lifts are primes in the allowed partner range and residue classes. All exceed 488273; the smallest is 2168671. The checker prints the full list and tests primality by trial division. Consequently w≤2 always and w=1 for y≤488273.

## Counting the small ordinary shifts

In the 43-element upstream list W, the only entries p for which z divides p+1 are

| p | v_z(p+1) |
|---:|---:|
| 262147 | 1 |
| 1073758207 | 1 |
| 2079620083 | 1 |
| 4295032831 | 1 |
| 17180131327 | 1 |
| 34360786951 | 2 |

The total is at most 7. The ten core primes contribute zero. The window theorem also controls the prime divisors of shifts outside W: whenever p≤B is an ordinary prime outside the core and W that occurs in n, either y divides p+1 or another ordinary prime outside the core and W divides p+1. Repeatedly applying this property descends strictly, since an odd prime dividing p+1 is at most (p+1)/2. A path therefore terminates at y.

For a formal reuse, the conclusion of `sourceWindowConstraints` only supplies an existential set X. Its internal proof defines the actual set of ordinary primes outside the core and W, then proves `sufficient` for that set at lines 407–426. The separate theorem `pairWindow64000000000` (line 2752 of the preceding reduction ending in `.R1.H1.R1.lean`) supplies the needed closed finite premise. Every odd divisor of the shift of a hypothetical leaf belongs to the three unspent core primes, W, or z. Every odd factor other than z occurs simply because a repeated factor would divide n twice and y was assumed absent from the shift. These are precisely the two hypotheses of that finite theorem. If reproducing the original choice of X, `noListedPartner` at line 4425 and y<17000000 ensure y∉W. The abundance inequalities with 8500000 or 350000 as lower cutoffs in later applications of the existential theorem play no part in this implication. [Merged window calculation and source argument](https://github.com/lefttosolve2/open-math-agents/pull/44980)

If z divides p+1 for one such p, choose a first successor r on a path to y. Then

    p+1 = 2 z j r,   jr≤488273,
    r=r_l,   r_0=y,   r_i=c_i r_(i−1)−1.

Here l may be zero, each c_i is even and at least 2, and all r_i with i≥1 are ordinary and 1 modulo 3. If C=∏c_i then r−1≥C(y−1), by induction from c_i≥2. Hence jC≤12 because y≥40423. The identity for p+1 uses distinct odd primes z and r. Each such p contributes exactly one z because j≤12 and r≠z.

For y≡1 modulo 3 all coefficients c_i must be 2 modulo 3. The possible r values are y, 2y−1, 4y−3, 8y−1 and 8y−7. For y≡2 modulo 3 they are y, 4y−1, 10y−1 and 8y−3. In p+1=2zjr the condition p≡1 modulo 3 is jr≡2 modulo 3. The coefficient j cannot be divisible by 5 or 7 because the core components 19+1 and 223+1 already use those simple primes, and 11 does not divide n by the simple-prime gap. The resulting (r,j) possibilities are

| y modulo 3 | (r,j) |
|---|---|
| 1 | (y,2), (y,8), (2y−1,2), (4y−3,2) |
| 2 | (y,1), (y,4), (4y−1,2) |

For y≡1 the last two cases cannot occur together. The ordinary node 4y−3 would itself use the simple target 2y−1, so another source p=4z(2y−1)−1 cannot use that target. Three simultaneous cases would require p=16zy−1 in the first residue class, or p=4z(4y−1)−1 in the second; either condition gives y≤61034. A scalar check for every prime y from 40423 through 61034 precludes three actual rows. It tests only necessary conditions for primality: failure of the base-2 Fermat congruence, or evenness, certifies a composite. Passing the test can retain extra candidates, and the computed maximum is already two. For y≥488274 there are no such p since jr≥y. Thus the small-shift total is ≤9 in general and ≤7 when y≥488274.

## Add the components

Valuation of the unitary product identity at z gives

    E = 1 + v_z(y^f+1) + Σ_(ordinary p≤B) v_z(p+1) + T.

For y≤488273 the middle term is at most 1+u, or at most u when u is even, by its even parity. The small-shift total is at most 9. For y≥488274 the middle term is at most 2+u and the small-shift total is at most 7. Substitution gives the asserted inequalities.

### When f is four times an odd integer

In this case E≤T+u+10 for every u. Moreover, if u is even then z does not divide y^f+1 and E≤T+10. To see this, first suppose z divides y^f+1. The order of y modulo z is a power of two, divides 2f, and does not divide f. Consequently the order is 8, and y^4≡−1 mod z. The four residues for y are 16, 4096, 61441 and 65521. Their four lifts modulo z² solving the same quartic are respectively 262164, 201333760, 4093764609 and 4294836205. Uniqueness follows by expanding (r+kz)^4, since 4r³ is a unit modulo z. The first lift is even and the others exceed the partner range. Hence v_z(y^4+1)=1. Odd-exponent LTE gives v_z(y^f+1)=1+u, and cross parity forces u odd. This also gives the necessary divisibility 65537∣f.

Among these four residue classes, the only allowed prime y≤488273 are 61441, 65521 and 331781. The small outside-W supplier table above retains respectively zero, one and zero possible suppliers. Therefore when the cross factor contributes, the binary term is 1, W contributes at most 7, the extras at most 1, and the cross term is 1+u. If the cross factor is absent the small-shift budget is at most 9. These estimates give the two claims.

From this directory run `python3 -I verify_supplier_valuations.py` with Python 3.12. The program extracts W from the local upstream reduction when available and compares it with the embedded 43-entry list, uses exact integers and requires no third-party packages.

## Squarefreeness of the entire binary component

Put D=2^a+1. If an odd prime d divides both a and D, put A=2^(a/d). Fermat gives A^d≡A mod d; hence d divides A+1. LTE implies d² divides D, so it is repeated in n. Since z has valuation one in D, only y can occur in gcd(a,D).

Assume y≡2 mod 3 and y divides both. The odd quotient Q=(A^y+1)/(A+1) is 1 modulo 3 (A≡1); its y-valuation is one. Therefore Q/y has some prime factor 2 modulo 3 distinct from y. It cannot be 5 since 2^a+1≡2 mod 5, and it cannot be ordinary. The other repeated prime z divides A+1 since a/y is 16 times an odd number, and Q≡y mod z excludes z as well. Thus gcd(a,D)=1 when y≡2 mod 3.

Any prime y dividing D has 2-adic order-part 32 for the base 2. This first gives y≡1 mod 32. Quadratic reciprocity for 2 then gives ord_y(2) dividing (y−1)/2, so 64 divides y−1. The accompanying finite check finds no integer satisfying 2^(y−1)≡1 modulo y² among all 132391 candidates in the partner range that are 1 modulo 64 and pass the mod-3 restriction, without assuming primality. The absence of base-2 Wieferich primes in this interval is also covered by [Dorais and Klyve's published computation](https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.html).

For a prime y dividing D, apply LTE at d=ord_y(2) dividing 2a and y−1. The last check gives v_y(D)=1+v_y(a). All other prime factors of D have valuation one. Therefore D/rad(D)=gcd(a,D). If y≡2 mod 3, D≡2 mod 3 and the single factor z≡2 mod 3 already accounts for this residue. Thus y would have even valuation if present; the coprimality just proved and the exact formula preclude this. In particular y does not divide D and D is squarefree whenever y is not 1 modulo 192.

## A finite cutoff for an imprimitive binary component

If the binary component is not squarefree, its repeated prime is the partner $y$, with $y\equiv1\pmod{192}$ and $a=16yu$ for an odd $u$. The existing exclusions for 3 and 5 and the Lean exclusion for 13 give $\gcd(u,195)=1$. Also $2^{16u}\equiv-1\pmod y$ by Fermat's theorem. For $a\le336211952$, the 186248 integer pairs satisfying the size, parity and congruence restrictions leave only $(a,y,u)=(336211952,110017,191)$. Thus the binary component is squarefree whenever $a<336211952$. The boundary triple passes these finite tests only. The calculation can be replayed with [verify_binary_cutoff.py](verify_binary_cutoff.py).
