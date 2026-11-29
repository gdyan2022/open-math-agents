import FourteenthOrdinaryBounds
import FourteenOrdinaryPrimes

/-! Bounding the remaining components of a rational abundance equation.
The indices need not be prime, and distinct indices may have equal weights.
Subbarao and Warren proved fixed-rank finiteness for unitary perfect numbers;
T. Goto (2007) gave a stronger bound for the whole number. Here a prescribed
initial rational product and the number of unaccounted components enter
separately. The resulting bound is used with the thirteen-prime prefix. -/
namespace UnitaryResidualComponents
open Finset FermatAdaptiveSeparation

private theorem missing_mass {ι : Type*} [DecidableEq ι] (U : Finset ι) (f : ι→ℚ)
    (pos : ∀p∈U,0 ≤ f p) : (∏p∈U,(1+f p))*(1-∑p∈U,f p) ≤ 1 := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert p U outside ih =>
    have fp := pos p (mem_insert_self _ _)
    have nn (v : ι) (mv : v∈U) : 0 ≤ f v := pos v (mem_insert_of_mem mv)
    have wh := ih nn
    rw [prod_insert outside,sum_insert outside]
    let u:=∑v∈U,f v
    let v:=∏v∈U,(1+f v)
    have hu : 0≤u := sum_nonneg nn
    have hv : 0≤v := prod_nonneg (fun i mi=>by linarith only [nn i mi])
    have spare := mul_nonneg (mul_nonneg hv fp) (add_nonneg hu fp)
    change v*(1-u)≤1 at wh
    change (1+f p)*v*(1-(f p+u))≤1
    nlinarith only [wh,spare]

/-- A nonempty remaining set contains a component at most 2 times the
original upper bound on its cardinality times the current denominator. -/
theorem first {ι : Type*} [DecidableEq ι] {U : Finset ι} {w : ι→ℕ} {N d R : ℕ}
    (dp : 0<d) (cap : U.card ≤ R) (non : U.Nonempty) (pos : ∀p∈U,0<w p)
    (perfect : ratio N d*(∏p∈U,unit (w p))=2) :
    ∃p∈U,w p ≤ 2*R*d := by
  let f := fun p=>1/(w p:ℚ)
  have one (p : ι) : 1 ≤ unit (w p) := le_add_of_nonneg_right (by positivity)
  have rp : 0<R := (card_pos.mpr non).trans_le cap
  have dr : (0:ℚ)<d := by exact_mod_cast dp
  have rR : (0:ℚ)<R := by exact_mod_cast rp
  obtain ⟨v,mv⟩ := non
  have vu : 1<unit (w v) := by
    unfold unit
    have vw : (0:ℚ)<w v := by exact_mod_cast pos v mv
    linarith only [one_div_pos.mpr vw]
  have product : 1 < ∏p∈U,unit (w p) := by
    have h := one_le_prod (s:=U.erase v) (f:=fun p=>unit (w p)) (fun p _=>one p)
    have t := vu.trans_le (le_mul_of_one_le_right (by linarith only [vu] : 0≤unit (w v)) h)
    rwa [mul_prod_erase U (fun p=>unit (w p)) mv] at t
  have below : ratio N d<2 := by
    by_contra! h
    have rise := mul_lt_mul_of_pos_left product (by linarith only [h] : 0<ratio N d)
    rw [mul_one,perfect] at rise
    linarith only [rise,h]
  have gapBound := gap dp le_rfl below
  have rn : 0 ≤ ratio N d := by unfold ratio; positivity
  have low := mul_le_mul_of_nonneg_left (missing_mass U f (fun p _=>by dsimp [f]; positivity)) rn
  change ratio N d*((∏p∈U,unit (w p))*(1-∑p∈U,f p)) ≤ ratio N d*1 at low
  rw [←mul_assoc,perfect,mul_one] at low
  by_contra! miss
  have sums : (∑p∈U,f p) < ∑_p∈U,1/(2*(R:ℚ)*d) := by
    apply sum_lt_sum_of_nonempty (show U.Nonempty from ⟨v,mv⟩)
    intro p mp
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast miss p mp)
  have capQ : (U.card:ℚ) ≤ R := by exact_mod_cast cap
  have upper : (∑_p∈U,1/(2*(R:ℚ)*d)) ≤ 1/(2*(d:ℚ)) := by
    calc _ = (U.card:ℚ)*(1/(2*(R:ℚ)*d)) := by simp
         _ ≤ (R:ℚ)*(1/(2*(R:ℚ)*d)) := mul_le_mul_of_nonneg_right capQ (by positivity)
         _ = _ := by field_simp
  have tiny := sums.trans_le upper
  have twice : 2*(1/(2*(d:ℚ)))=1/(d:ℚ) := by field_simp
  linarith only [tiny,twice,gapBound,low]

private theorem grow {ι : Type*} [DecidableEq ι] {w : ι→ℕ} (R k : ℕ) :
    ∀ (U:Finset ι) (N d:ℕ),U.card=k → 0<d → k ≤ R → (∀p∈U,0<w p) →
    ratio N d*(∏p∈U,unit (w p))=2 → ∀p∈U,w p ≤ (2*R*d)^(2^(k-1)) := by
  induction k with
  | zero =>
    intro U N d size _ _ _ _ p mp
    have positive := card_pos.mpr (show U.Nonempty from ⟨p,mp⟩)
    omega
  | succ k ih =>
    intro U N d size dp cap pos perf p mp
    obtain ⟨v,mv,bound⟩ := first dp (size ▸ cap) (show U.Nonempty from ⟨p,mp⟩) pos perf
    have rp : 0<R := by omega
    have basePos : 0<2*R*d := by positivity
    by_cases same : p=v
    · subst p
      apply bound.trans
      simpa only [pow_one] using Nat.pow_le_pow_right basePos
        (show 1 ≤ 2^((k+1)-1) from Nat.one_le_two_pow)
    let V := U.erase v
    have lowerSize : V.card=k := by
      rw [show V=U.erase v from rfl,card_erase_of_mem mv,size]
      omega
    have left : p∈V := mem_erase.mpr ⟨same,mp⟩
    have kp : 0<k := lowerSize ▸ card_pos.mpr (show V.Nonempty from ⟨p,left⟩)
    have next : ratio (N*(w v+1)) (d*w v)*(∏p∈V,unit (w p))=2 := by
      rw [←join dp (pos v mv),mul_assoc]
      change ratio N d*(unit (w v)*(∏p∈U.erase v,unit (w p)))=2
      rw [mul_prod_erase U (fun p=>unit (w p)) mv]
      exact perf
    have h := ih V (N*(w v+1)) (d*w v) lowerSize (Nat.mul_pos dp (pos v mv)) (by omega)
      (fun a ma=>pos a (mem_of_mem_erase ma)) next p left
    have basecap : 2*R*(d*w v) ≤ (2*R*d)^2 := by
      rw [pow_two,←Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ bound
    have power : 2*2^(k-1) = 2^((k+1)-1) := by
      rw [Nat.add_sub_cancel,show 2^k=2^(k-1+1) from congrArg (fun i:ℕ=>2^i) (by omega)]
      rw [pow_succ,Nat.mul_comm]
    calc w p ≤ _ := h
         _ ≤ ((2*R*d)^2)^(2^(k-1)) := Nat.pow_le_pow_left basecap _
         _ = _ := by rw [←pow_mul,power]

theorem component_bound {ι : Type*} [DecidableEq ι] {U : Finset ι} {w : ι→ℕ} {N d D R : ℕ}
    (dp : 0<d) (dc : d ≤ D) (capacity : U.card ≤ R) (pos : ∀p∈U,0<w p)
    (perfect : ratio N d*(∏p∈U,unit (w p))=2) :
    ∀p∈U,w p ≤ (2*R*D)^(2^(R-1)) := by
  intro p mp
  have firstBound := grow (w:=w) R U.card U N d rfl dp capacity pos perfect p mp
  have rp : 0<R := (card_pos.mpr (show U.Nonempty from ⟨p,mp⟩)).trans_le capacity
  have big : 0<D := dp.trans_le dc
  exact (firstBound.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2*R) dc) _)).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right capacity 1)))

theorem high {ι : Type*} [DecidableEq ι] {U : Finset ι} {w : ι→ℕ} {N d : ℕ}
    (dp : 0<d) (dc : d ≤ 2^114) (capacity : U.card ≤ 14) (pos : ∀p∈U,0<w p)
    (perfect : ratio N d*(∏p∈U,unit (w p))=2) :
    ∀p∈U,w p ≤ 2^974848 := by
  intro p mp
  have h := component_bound dp dc capacity pos perfect p mp
  calc w p ≤ _ := h
       _ ≤ (2^119)^(2^(14-1)) := Nat.pow_le_pow_left (by decide : 2*14*2^114 ≤ 2^119) _
       _ = 2^974848 := by rw [←pow_mul]; congr 1

end UnitaryResidualComponents

/-! After the first thirteen ordinary primes, the remaining binary,
repeated and ordinary components have an exact rational product. -/
namespace FermatResidualActual
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatFourteenthActual FermatAdaptiveSeparation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052 (unitComponentBalance)

def rest (n q r t:ℕ) := n.primeFactors\C q r t
def weight (n p:ℕ):ℕ := p^n.factorization p

theorem prepare {n y z q r t:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (known:core⊆ordinary n {y,z})
    (qm:q∈ordinary n {y,z}\core) (rm:r∈ordinary n {y,z}\insert q core)
    (tm:t∈ordinary n {y,z}\insert r (insert q core)) :
    2∈rest n q r t ∧ (rest n q r t).card+10 ≤ (ordinary n {y,z}).card ∧
    (∀p∈rest n q r t,0<weight n p) ∧ ratio (num q r t) (den q r t)*
      (∏p∈rest n q r t,unit (weight n p))=2 := by
  let P:=ordinary n {y,z}
  have sub:C q r t⊆P:=insert_subset (mem_sdiff.mp tm).1 (insert_subset (mem_sdiff.mp rm).1
    (insert_subset (mem_sdiff.mp qm).1 known))
  have all:P⊆n.primeFactors:=fun _ hp=>mem_of_mem_erase (mem_filter.mp hp).1
  have suball:=sub.trans all
  have bin:2∈rest n q r t:=mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,hn.2.ne'⟩,
    fun h=>(prime (sub h)).2 rfl⟩
  have up:n.primeFactors⊆insert 2 (insert y (insert z P)):=by
    intro p hp
    by_cases e:p=2
    · simp [e]
    by_cases f:p=y
    · simp [f]
    by_cases g:p=z
    · simp [g]
    apply mem_insert_of_mem; apply mem_insert_of_mem; apply mem_insert_of_mem
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨e,hp⟩,by simp [f,g]⟩
  have bound:=card_le_card up
  have c1:=card_insert_le 2 (insert y (insert z P))
  have c2:=card_insert_le y (insert z P)
  have c3:=card_insert_le z P
  have cc:core.card=10:=by decide +kernel
  have ci:(C q r t).card=13:=by simp [C,(mem_sdiff.mp tm).2,(mem_sdiff.mp rm).2,(mem_sdiff.mp qm).2,cc]
  have counts:=card_sdiff_add_card_eq_card suball
  have count:(rest n q r t).card+10 ≤ P.card:=by unfold rest; omega
  have pos (p:ℕ) (mp:p∈rest n q r t):0<weight n p:=
    pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp mp).1).pos _
  have first (p:ℕ) (mp:p∈C q r t) : weight n p=p := by
    have pp:= (prime (sub mp)).1
    have positive:=pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (suball mp))
    have no:¬2 ≤ n.factorization p:=fun h=>(mem_filter.mp (sub mp)).2 ((spec p).mpr
      ⟨pp,(prime (sub mp)).2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    simp only [weight,show n.factorization p=1 by omega,pow_one]
  have A:=prefix_ratio (prime (mem_sdiff.mp qm).1).1.pos (prime (mem_sdiff.mp rm).1).1.pos
    (prime (mem_sdiff.mp tm).1).1.pos (mem_sdiff.mp qm).2 (mem_sdiff.mp rm).2 (mem_sdiff.mp tm).2
  have p0:(∏p∈C q r t,unit (weight n p))=ratio (num q r t) (den q r t):=by
    calc _ = ∏p∈C q r t,unit p:=prod_congr rfl (fun p hp=>congrArg unit (first p hp))
         _ = _ := A
  have total:(∏p∈n.primeFactors,unit (weight n p))=2:=by
    simpa only [unit,weight,Nat.cast_pow] using unitComponentBalance hn
  have fact:=prod_sdiff (f:=fun p=>unit (weight n p)) suball
  rw [p0,total,mul_comm] at fact
  exact ⟨bin,count,pos,fact⟩

end FermatResidualActual

/-! The remaining component count after the first thirteen ordinary primes
bounds the binary exponent. Exterior parity supplies the next even count. -/
namespace FermatResidualCounts
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatFourteenthActual FermatResidualActual

theorem counts {n y z:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne:y≠z)
    (yl:25000 ≤ y) (yh:y ≤ FermatBaseInterval.maximumY)
    (branch:(z=65537 ∧ 40423 ≤ y ∧ 897 ≤ n.factorization 2) ∨
      (167772161 ≤ z ∧ z%3=2 ∧ 974849 ≤ n.factorization 2))
    (known:core⊆ordinary n {y,z}) :
    (if z=65537 then 16 else 26) ≤ (ordinary n {y,z}).card := by
  have zl:3<z:=by rcases branch with h|h <;> omega
  have br:(z=65537 ∧ 40423 ≤ y) ∨ (167772161 ≤ z ∧ z%3=2):=branch.imp
    (fun h=>⟨h.1,h.2.1⟩) (fun h=>⟨h.1,h.2.1⟩)
  have a48:48 ≤ n.factorization 2:=by rcases branch with h|h <;> omega
  obtain ⟨q,qm,r,rm,t,tm,qr,rt,qc,rc,tc,_⟩:=FermatThirteenthComplete.first_three hn two spec ne yl yh br a48 known
  obtain ⟨binary,count,pos,balance⟩:=prepare hn two spec known qm rm tm
  have qp:=(prime (mem_sdiff.mp qm).1).1.pos
  have rp:=(prime (mem_sdiff.mp rm).1).1.pos
  have tp:=(prime (mem_sdiff.mp tm).1).1.pos
  have dp:0<den q r t:=by unfold den; positivity
  obtain ⟨k,ev⟩:=FermatOutsideParity.even_card hn two spec ne (by omega) zl known
  have sizes:=card_sdiff_add_card_eq_card known
  have cs:core.card=10:=by decide +kernel
  rcases branch with ⟨eq,ymin,ab⟩|⟨zmin,res,ab⟩
  · subst z
    simp only [if_true]
    change q<177482 at qc
    change r ≤ 2500000 at rc
    have dc:den q r t ≤ 2^109:=by
      calc _ ≤ 34360432957*177481*2500000*26100000000 := by unfold den; gcongr <;> omega
           _ ≤ 2^109 := by decide +kernel
    by_contra! bad
    have few:(rest n q r t).card ≤ 4:=by omega
    have h:=UnitaryResidualComponents.component_bound dp dc few pos balance 2 binary
    have cap:2^n.factorization 2 ≤ (2^112)^(2^(4-1)):=by
      exact h.trans (Nat.pow_le_pow_left (by decide : 2*4*2^109 ≤ 2^112) _)
    rw [←pow_mul] at cap
    have last:n.factorization 2 ≤ 896:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cap
    omega
  · have nz:z≠65537:=by omega
    simp only [nz,if_false]
    simp [FermatEleventhActual.cutoff,nz] at qc
    simp [FermatTwelfthActual.limit,nz] at rc
    have dc:den q r t ≤ 2^114:=by
      calc _ ≤ 34360432957*155383*40000000*26100000000 := by unfold den; gcongr <;> omega
           _ ≤ 2^114 := by decide +kernel
    by_contra! bad
    have few:(rest n q r t).card ≤ 14:=by omega
    have h:=UnitaryResidualComponents.high dp dc few pos balance 2 binary
    change 2^n.factorization 2 ≤ 2^974848 at h
    have cap:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
    omega

end FermatResidualCounts
