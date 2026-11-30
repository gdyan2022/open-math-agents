import BinaryFixed8039FiftyTwo

/-! The same finite prefix certificates give seven more required ordinary
primes per additional prime factor of the odd binary multiplier. -/
namespace FermatFixed8039Scaled
open Finset FermatFixed8039Box FermatFixedPool8039Large FermatFixedPoolActual
open FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

private theorem capacity {R : ℕ} (large : 7≤R) (t : ℕ) : R+7*t ≤ R*2^t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,←Nat.mul_assoc]
    have lowerR : R≤R*2^k := by simpa only [mul_one] using Nat.mul_le_mul_left R (Nat.one_le_two_pow (n:=k))
    omega

private theorem scale {b : ℕ} (large : 2≤b) (t : ℕ) : (b+t)*2^(7*t)≤b*193^t := by
  induction t with
  | zero => simp
  | succ k ih =>
    have cf : (b+(k+1))*128≤(b+k)*193 := by omega
    rw [show 7*(k+1)=7*k+7 by omega,pow_add,pow_succ 193]
    calc _=((b+(k+1))*128)*2^(7*k) := by ring
         _≤((b+k)*193)*2^(7*k) := Nat.mul_le_mul_right _ cf
         _=((b+k)*2^(7*k))*193 := by ring
         _≤(b*193^k)*193 := Nat.mul_le_mul_right _ ih
         _ = _ := by ring

private theorem enlarge {R d b t : ℕ} (r7 : 7≤R) (b2 : 2≤b) (cap : 2*R*d≤2^b) :
    2*(R+7*t)*d≤2^(b+t) ∧ (b+t)*2^(R+7*t-1) ≤ (b*2^(R-1))*193^t := by
  refine ⟨?_,?_⟩
  · rw [pow_add]
    calc 2*(R+7*t)*d ≤ 2*(R*2^t)*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (capacity r7 t))
         _ = (2*R*d)*2^t := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ cap
  · rw [show R+7*t-1=(R-1)+7*t by omega,pow_add]
    calc _ = ((b+t)*2^(7*t))*2^(R-1) := by ring
         _ ≤ (b*193^t)*2^(R-1) := Nat.mul_le_mul_right _ (scale b2 t)
         _ = _ := by ring

theorem count {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    50+7*(m.primeFactorsList.length-2)<(ordinary n {65537,y}).card := by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  let t:=m.primeFactorsList.length-2
  by_contra! few
  change (ordinary n {65537,1543489}).card≤50+7*t at few
  let X:=selected n w.pool.toFinset
  have lg:=FermatFixed8039Box.legal h
  obtain ⟨a,e,f⟩:=FermatFixed8039Box.powers h bad
  have g : FermatFixed8039Box.grid⊆rectangle 65537 1543489 3 3 := by decide +kernel
  have ok:=rect_ok (by norm_num1 : Nat.Prime 65537) ((h.repeats 1543489).mp (by simp)).1 3 3
  obtain ⟨hi,lo⟩:=FermatFixedPoolActual.bounds (B:=100000000000000) h (by decide) a e f w.pool.toFinset lg
    (fun p mem cap=>List.mem_toFinset.mpr (pool h p mem cap)) FermatFixed8039Box.grid FermatFixed8039Box.cut
    (fun d mem=>ok d (g mem)) (by decide +kernel)
  obtain ⟨need,clash⟩:=selected_constraints h w.pool.toFinset lg
  have c : Context X := by
    refine ⟨⟨need,clash⟩,filter_subset _ _,hi,lo,?_⟩
    intro S ss N d R b r7 b2 cnt dp val cap lt
    have sub : core∪S⊆ordinary n {65537,1543489} := union_subset (base h) (fun _ s=>(mem_sdiff.mp (lg (ss s))).1)
    obtain ⟨newcap,scaled⟩:=enlarge (t:=t) r7 b2 cap
    have bound:=FermatPrefixComponent.estimate h (core∪S) sub few (R:=R+7*t) (by omega) dp val newcap
    have adj := Nat.mul_lt_mul_of_pos_right lt (pow_pos (by decide : 0<193) t)
    have growth:=FermatLastBinaryPeriod.growth h bad
    exact (not_lt_of_ge growth) (bound.trans_lt (scaled.trans_lt adj))
  have st:=start c.law c.sub
  apply node0 c
  exact st

end FermatFixed8039Scaled
