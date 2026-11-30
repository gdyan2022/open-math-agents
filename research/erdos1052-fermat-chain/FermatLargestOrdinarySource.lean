import FermatMultiplierConsequences
import FermatFixed8039FixedPhase
import FermatFixed8039Incoming

/-! The largest ordinary prime must be supplied by an exceptional component.
The supplying component imposes a power-of-two congruence on that prime. -/
namespace FermatLargestOrdinarySource
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open FermatFixed8039Phase (y)
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatOddSources

theorem row_order {p b e k:ℕ} (hp:p.Prime) (nt:p≠2) (factor:2^k∣e) (root:p∣1+b^e):
    2^(k+1)∣p-1:=by
  let _ : Fact p.Prime:=⟨hp⟩
  obtain ⟨v,eq⟩:=factor
  let x:ZMod p:=(b:ZMod p)^v
  have neg:x^(2^k)=-1:=by
    have hz:(((1+b^e:ℕ):ZMod p))=0:=(ZMod.natCast_eq_zero_iff _ _).mpr root
    push_cast at hz
    rw [eq,Nat.mul_comm (2^k),pow_mul] at hz
    exact eq_neg_of_add_eq_zero_right hz
  have nx:x≠0:=by
    intro z
    rw [z,zero_pow (by positivity : (2:ℕ)^k≠0)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  have one:(-1:ZMod p)≠1:=by
    intro f
    have z:(2:ZMod p)=0:=by linear_combination -f
    exact nt ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp z))
  have ord:orderOf x=2^(k+1):=by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
    · rw [pow_succ,pow_mul,neg]; norm_num
    · intro r rp rd
      have two:r=2:=(Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow rd)
      subst r
      simpa only [pow_succ,Nat.mul_div_cancel _ (by decide : 0<2),neg] using one
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one nx

theorem largest {n m p:ℕ} (h:Branch n y m) (pm:p∈ordinary n {65537,y})
    (maxi:∀q∈ordinary n {65537,y},q≤p):
    (p∣seed n ∧ 64∣p-1) ∨ (p∣shift n 65537 ∧ 16384∣p-1) ∨ (p∣shift n y ∧ 131072∣p-1):=by
  obtain ⟨pp,nt⟩:=prime pm
  by_cases bin:p∣seed n
  · exact Or.inl ⟨bin,FermatBinaryCongruences.residue64 pp nt (by simpa only [seed,h.exponent] using bin)⟩
  by_cases z:p∣shift n 65537
  · exact Or.inr (Or.inl ⟨z,row_order (k:=13) pp nt (FermatFixed8039FixedPhase.phases h).1 z⟩)
  by_cases b:p∣shift n y
  · exact Or.inr (Or.inr ⟨b,row_order (k:=16) pp nt (FermatFixed8039Higher.partner_phase h) b⟩)
  obtain ⟨q,⟨qm,dv⟩,_⟩:=FermatFixed8039Incoming.ordinary_parent h pm bin b z
  have hi:=maxi q qm
  obtain ⟨qp,qn⟩:=prime qm
  have po:=pp.odd_of_ne_two nt
  have qo:=qp.odd_of_ne_two qn
  obtain ⟨k,eq⟩:=dv
  have lb:2≤k:=by
    by_contra! small
    rcases (show k=0 ∨ k=1 by omega) with c|c
    · rw [c,mul_zero] at eq; omega
    · rw [c,mul_one] at eq; obtain ⟨s,es⟩:=po; obtain ⟨t,et⟩:=qo; omega
  have ge:=Nat.mul_le_mul_left p lb
  rw [Nat.mul_two,←eq] at ge
  have big:=pp.two_le
  omega

theorem distant {n u m:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)):
    ∃p∈ordinary n {65537,u}, (∀q∈ordinary n {65537,u},q≤p) ∧
      10^(1577*4^(m.primeFactorsList.length-2))<p ∧
      ((p∣seed n ∧ 64∣p-1) ∨ (p∣shift n 65537 ∧ 16384∣p-1) ∨ (p∣shift n u ∧ 131072∣p-1)):=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  obtain ⟨s,sm,high⟩:=FermatSmoothWindowScaling.farthest h bad
  let P:=ordinary n {65537,y}
  have sp:s∈P:=(mem_sdiff.mp sm).1
  let p:=P.max' ⟨s,sp⟩
  have pm:p∈P:=P.max'_mem _
  have dom:∀q∈P,q≤p:=fun q hq=>P.le_max' q hq
  exact ⟨p,pm,dom,high.trans_le (dom s sp),largest h pm dom⟩
end FermatLargestOrdinarySource
#print axioms FermatLargestOrdinarySource.row_order
#print axioms FermatLargestOrdinarySource.largest
#print axioms FermatLargestOrdinarySource.distant
