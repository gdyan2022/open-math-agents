import FermatPeriodDivisorFamily

/-! Every composite divisor of the cofactor has its own distant binary
prime, including indices below half the repeated partner. -/
namespace FermatCompositeExtraIndex
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatSymbolicMixedRoots
open FermatFixed8039Phase (y)
open FermatFixed8039BinaryBlocks (rank)

private theorem room {q r:ℕ} (qp:q.Prime) (rp:r.Prime) (ql:331≤q) (rl:331≤r):
    270*6210+(q+r)+1 ≤ 15999*((2*(q*r)).totient/1000):=by
  have step:=FermatPrimitiveMultiplierGrowth.totient_step q r rp
  have form:(2*q).totient=q-1:=by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr (qp.odd_of_ne_two (by omega))),
      Nat.totient_two,Nat.totient_prime qp,one_mul]
  rw [form,Nat.mul_comm r q] at step
  set T:=(2*(q*r)).totient
  have raw:1000*(270*6210+(q+r)+1)+15999*999 ≤ 15999*((r-1)*(q-1)):=by
    obtain ⟨i,hi⟩:=Nat.exists_eq_add_of_le ql
    obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le rl
    rw [hi,hj,show 331+j-1=330+j by omega,show 331+i-1=330+i by omega]
    nlinarith [Nat.zero_le (i*j)]
  have amp:=Nat.mul_le_mul_left 15999 step
  have rem:=Nat.mod_lt T (by decide : 0<1000)
  have div:=Nat.mod_add_div T 1000
  change 15999*((r-1)*(q-1)) ≤ 15999*T at amp
  change 270*6210+(q+r)+1 ≤ 15999*(T/1000)
  omega

private theorem len {q v:ℕ} (qp:q.Prime) (vp:0<v):
    (q*v).primeFactorsList.length=1+v.primeFactorsList.length:=by
  have eq:=(Nat.perm_primeFactorsList_mul qp.ne_zero vp.ne').length_eq
  simpa only [Nat.primeFactorsList_prime qp,List.length_append,List.length_singleton] using eq

set_option maxRecDepth 12000 in
theorem divisor {n u m t s:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n))
    (shape:m=12408108071*t) (dv:s∣t) (two : 2 ≤ s.primeFactorsList.length):
    ∃p∈ranked n u s,10^(81*4^(s.primeFactorsList.length-2))<p:=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  have mp:=h.odd.pos
  have tp:0<t:=by by_contra! zero; rw [show t=0 by omega,mul_zero] at shape; omega
  have sp:=Nat.pos_of_dvd_of_pos dv tp
  have sn:s≠1:=by rintro rfl; simp at two
  obtain ⟨q,qp,v,sv⟩:=Nat.exists_prime_and_dvd sn
  have vp:0<v:=by by_contra! z; rw [show v=0 by omega,mul_zero] at sv; omega
  have first:=len qp vp
  rw [←sv] at first
  have vn:v≠1:=by rintro rfl; simp at first; omega
  obtain ⟨r,rp,w,vw⟩:=Nat.exists_prime_and_dvd vn
  have wp:0<w:=by by_contra! z; rw [show w=0 by omega,mul_zero] at vw; omega
  have second:=len rp wp
  rw [←vw] at second
  have sw:s=(q*r)*w:=by rw [sv,vw,mul_assoc]
  have st:s∣m:=dv.trans (shape ▸ dvd_mul_left _ _)
  have vds:v∣s:=sv ▸ dvd_mul_left _ _
  have wds:w∣s:=sw ▸ dvd_mul_left _ _
  have ql:=FermatMultiplierCofactorGap.least h bad shape qp ((sv ▸ dvd_mul_right _ _).trans dv)
  have rl:=FermatMultiplierCofactorGap.least h bad shape rp (((vw ▸ dvd_mul_right _ _).trans vds).trans dv)
  have rough (p:ℕ) (pm:p∈w.primeFactorsList):p.Prime ∧ 331≤p:=by
    have pp:=Nat.prime_of_mem_primeFactorsList pm
    exact ⟨pp,FermatMultiplierCofactorGap.least h bad shape pp (((Nat.dvd_of_mem_primeFactorsList pm).trans wds).trans dv)⟩
  have lo:= (Nat.mul_le_mul ql rl).trans (Nat.le_mul_of_pos_right (q*r) wp)
  have ry:rank y=8039:=by
    have per:=(FermatLastBinaryPeriod.data h bad).2.1
    unfold FermatGlobalPartnerPeriod.period at per
    change orderOf (-((2:ZMod 1543489)^16))=8039 at per
    rw [show (2:ZMod 1543489)^16=65536 by norm_num1] at per
    exact per
  have rz:rank 65537=1:=by rw [rank,show -(65536:ZMod 65537)=1 by decide +kernel,orderOf_one]
  have eligible:FermatPrimitiveSourceWindow.eligible ((q*r)*w):=Or.inr ⟨by omega,by omega⟩
  have upper (a:ℕ):a≤2^(a-1):=by have:=Nat.lt_two_pow_self (n:=a-1); omega
  have ix:2*(q*r)≤2^(q+r):=by
    calc 2*(q*r)≤2*(2^(q-1)*2^(r-1)):=Nat.mul_le_mul_left 2 (Nat.mul_le_mul (upper q) (upper r))
         _=2^(1+(q-1+(r-1))):=by rw [pow_add _ 1, pow_one,pow_add]
         _≤2^(q+r):=Nat.pow_le_pow_right (by decide) (by omega)
  have cap:FermatSmoothParityCount.count 270 17 14≤6210:=by rw [FermatSmoothCountArithmetic.count_eq]; decide +kernel
  have answer:=FermatPrimitiveMultiplierGrowth.scaled_for (F:=81) h wp (sw ▸ st) rough (Nat.mul_pos qp.pos rp.pos)
    eligible (by omega : 1≤q+r) ix (room qp rp ql rl) cap (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [←sw] at answer
  rwa [show s.primeFactorsList.length-2=w.primeFactorsList.length by omega]

end FermatCompositeExtraIndex
#print axioms FermatCompositeExtraIndex.divisor
