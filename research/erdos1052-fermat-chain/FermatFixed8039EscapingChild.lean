import FermatFixed8039Rows

/-! An ordinary source that consists of the entire partner half has
a successor outside any window of bounded multiplicative capacity. -/
namespace FermatFixed8039EscapingChild
open Finset FermatFixed8039Phase FermatK4MultiplierWindow FermatK4CutoffPrimes
open FermatActualExterior FermatOddSources FermatBand7933 FermatSquarefreeRow7933

theorem growth {b e c g A:ℕ} (floor:2^c ≤ b) (size:g+2<c*e) (form:4*A=b^e+3) : 2^g<A:=by
  by_contra! small
  have lo:2^(c*e) ≤ b^e:=by rw [pow_mul]; exact Nat.pow_le_pow_left floor _
  have hi:4*A ≤ 2^(g+2):=by
    rw [pow_add,mul_comm (2^g)]
    exact Nat.mul_le_mul_left 4 small
  have strict:2^(g+2)<2^(c*e):=Nat.pow_lt_pow_right (by decide : 1<2) size
  omega

theorem escape {A W H L g:ℕ} {S P:Finset ℕ} (sf:Squarefree A) (ordinary:A.primeFactors⊆P)
    (cover:∀p∈P,p≤W →p∈S) (size:S.card≤H) (bits:W≤2^L) (cap:H*L≤g)
    (big:2^g<A) : ∃p∈A.primeFactors,W<p:=by
  by_contra! all
  have sub:A.primeFactors⊆S:=fun p hp=>cover p (ordinary hp) (all p hp)
  have power: A ≤ (2^L)^A.primeFactors.card:=calc
    A = ∏p∈A.primeFactors,p := (Nat.prod_primeFactors_of_squarefree sf).symm
    _ ≤ ∏_p∈A.primeFactors,2^L := Finset.prod_le_prod' (fun p hp=>(all p hp).trans bits)
    _ = _ := by simp
  rw [←pow_mul] at power
  have ex:L*A.primeFactors.card≤g:=by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right L ((card_le_card sub).trans size)).trans cap
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0<2) ex).trans' power)) big

theorem ordinary_successor {n m W H L g Q A:ℕ} {S:Finset ℕ} (h:Branch n y m)
    (qo:Q∈ordinary n {65537,y}) (shape:2*A=Q+1) (no2:¬2∣A) (noy:¬y∣A) (noz:¬65537∣A)
    (cover:∀p∈ordinary n {65537,y},p≤W →p∈S) (size:S.card≤H) (bits:W≤2^L)
    (cap:H*L≤g) (large:2^g<A) :
    ∃p∈ordinary n {65537,y}, W<p ∧ p∣shift n Q:=by
  have qp:=mem_of_mem_erase (mem_filter.mp qo).1
  have qs:=simple h qp (ne_of_mem_erase (mem_filter.mp qo).1)
    (fun v=>(mem_filter.mp qo).2 (by simp [v])) (fun v=>(mem_filter.mp qo).2 (by simp [v]))
  have shiftQ:shift n Q=2*A:=by rw [shift,qs,pow_one,add_comm,shape]
  have div:A∣shift n Q:=shiftQ ▸ dvd_mul_left _ _
  have all:A.primeFactors⊆ordinary n {65537,y}:=by
    intro p pm
    have pd:=Nat.dvd_of_mem_primeFactors pm
    have nt:p≠2:=fun eq=>no2 (eq ▸ pd)
    have nz:p≠65537:=fun eq=>noz (eq ▸ pd)
    have ny:p≠y:=fun eq=>noy (eq ▸ pd)
    exact mem_filter.mpr ⟨member h.perfect qp (Nat.prime_of_mem_primeFactors pm) nt (pd.trans div),
      by simp [nz,ny]⟩
  have square:Squarefree A:=by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp sq
    have pd:p∣A:=(dvd_mul_right p p).trans sq
    have mem:=all (Nat.mem_primeFactors.mpr ⟨pp,pd,(Nat.zero_le _ |>.trans_lt large).ne'⟩)
    have nt: p≠2:=(FermatActualExterior.prime mem).2
    have dvd:p*p∣2*n:=(sq.trans div).trans ((total h.perfect) ▸ dvd_prod_of_mem (shift n) qp)
    rw [←pow_two] at dvd
    have cop:=((Nat.coprime_primes pp Nat.prime_two).mpr nt).pow_left 2
    exact (mem_filter.mp mem).2 ((h.repeats p).mpr ⟨pp,nt,cop.dvd_of_dvd_mul_left dvd⟩)
  obtain ⟨p,pm,high⟩:=escape square all cover size bits cap large
  exact ⟨p,all pm,high,(Nat.dvd_of_mem_primeFactors pm).trans div⟩

theorem component {n m W H L g e Q:ℕ} {S:Finset ℕ} (h:Branch n y m)
    (qo:Q∈ordinary n {65537,y}) (ep:0<e) (epower:65536∣e) (form:y^e+1=2*Q)
    (cover:∀p∈ordinary n {65537,y},p≤W →p∈S) (size:S.card≤H) (bits:W≤2^L)
    (cap:H*L≤g) (margin:g+2<20*65536) :
    ∃p∈ordinary n {65537,y}, W<p ∧ p∣shift n Q:=by
  let A:=(Q+1)/2
  have qOdd:Odd Q:=(FermatActualExterior.prime qo).1.odd_of_ne_two (FermatActualExterior.prime qo).2
  have shape:2*A=Q+1:=Nat.mul_div_cancel' qOdd.add_one.two_dvd
  have norm:4*A=y^e+3:=by omega
  have lower:65536≤e:=Nat.le_of_dvd ep epower
  have height:g+2<20*e:=by omega
  have large:=growth (by decide : 2^20≤y) height norm
  have no2:¬2∣A:=by
    have y8:y^e≡1 [MOD 8]:=by simpa only [one_pow] using (show y≡1 [MOD 8] by decide).pow e
    change y^e%8=1%8 at y8
    omega
  have noy:¬y∣A:=by
    intro dvd
    have bad:y∣y^e+3:=norm ▸ dvd_mul_of_dvd_right dvd 4
    have own:y∣y^e:=dvd_pow_self y ep.ne'
    have three:y∣3:=(Nat.dvd_add_right own).mp bad
    exact (by decide : ¬y∣3) three
  have noz:¬65537∣A:=by
    let _ : Fact (Nat.Prime 65537):=⟨by norm_num1⟩
    have nz:(y:ZMod 65537)≠0:=by decide
    have period:(y:ZMod 65537)^65536=1:=ZMod.pow_card_sub_one_eq_one nz
    obtain ⟨j,eq⟩:=epower
    have one:(y:ZMod 65537)^e=1:=by rw [eq,pow_mul,period,one_pow]
    intro d
    have hit:65537∣y^e+3:=norm ▸ dvd_mul_of_dvd_right d 4
    have zero:=(ZMod.natCast_eq_zero_iff _ _).mpr hit
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,one] at zero
    exact (by decide : (1:ZMod 65537)+3≠0) zero
  exact ordinary_successor h qo shape no2 noy noz cover size bits cap large

theorem successor_of_bits {n m W H L g:ℕ} {S:Finset ℕ} (h:Branch n y m)
    (primeQ:(half n y).Prime)
    (cover:∀p∈ordinary n {65537,y},p≤W →p∈S) (size:S.card≤H) (bits:W≤2^L)
    (cap:H*L≤g) (margin:g+2<20*65536) :
    ∃p∈ordinary n {65537,y}, W<p ∧ p∣shift n (half n y):=by
  let e:=n.factorization y
  let Q:=half n y
  have gy:=(FermatFixed8039Rows.rows h).1
  have form:y^e+1=2*Q:=by
    have f:=gy.2.2.1
    rw [Nat.prod_primeFactors_of_squarefree gy.2.1] at f
    simpa only [Q,e,shift,add_comm (1:ℕ)] using f
  have epower:65536∣e:=FermatFixed8039Higher.partner_phase h
  obtain ⟨yp,y2,ys⟩:=(h.repeats y).mp (by simp)
  have eb:2≤e:=(yp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp ys
  have qn:Q∈(half n y).primeFactors:=Nat.mem_primeFactors.mpr ⟨primeQ,dvd_rfl,primeQ.ne_zero⟩
  have qo:Q∈ordinary n {65537,y}:=(mem_sdiff.mp (gy.2.2.2.1 Q qn).1).1
  exact component h qo (Nat.zero_lt_two.trans_le eb) epower form cover size bits cap margin

theorem successor {n m W H L:ℕ} {S:Finset ℕ} (h:Branch n y m)
    (primeQ:(half n y).Prime) (cover:∀p∈ordinary n {65537,y},p≤W →p∈S)
    (size:S.card≤H) (bits:W≤2^L) (cap:H*L≤1300000) :
    ∃p∈ordinary n {65537,y}, W<p ∧ p∣shift n (half n y):=
  successor_of_bits h primeQ cover size bits cap (by decide)

end FermatFixed8039EscapingChild
#print axioms FermatFixed8039EscapingChild.growth
#print axioms FermatFixed8039EscapingChild.component
#print axioms FermatFixed8039EscapingChild.successor
