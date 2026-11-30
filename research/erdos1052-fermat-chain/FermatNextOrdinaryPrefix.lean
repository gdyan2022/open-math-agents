import BinaryPrefixComponentBound
import BinaryOrdinaryPoolStructure
import FermatRankMassLookahead

/-! Isolate the least ordinary prime omitted by a known prefix, with
an upper bound from the exact abundance gap and the residual count. -/
namespace FermatNextOrdinaryPrefix
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatK4CutoffPrimes
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatAdaptiveSeparation (unit ratio)
open FermatResidualActual (weight)

private theorem gap_cap {U:Finset ℕ} {w:ℕ→ℕ} {N d R u:ℕ} (cnt:U.card≤R)
    (perf:ratio N d*(∏p∈U,unit (w p))=2)
    (room:ratio N d<2*(1-(R:ℚ)/((u:ℚ)+1))) : ∃q∈U,w q≤u:=by
  by_contra! larger
  have sums:(∑q∈U,1/(w q:ℚ))≤(R:ℚ)/((u:ℚ)+1):=by
    calc _ ≤ ∑_q∈U,1/((u:ℚ)+1) := sum_le_sum (fun q hq=>one_div_le_one_div_of_le
           (by positivity) (by exact_mod_cast larger q hq))
         _ = (U.card:ℚ)/((u:ℚ)+1) := by rw [sum_const,nsmul_eq_mul]; ring
         _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast cnt) (by positivity)
  have nn:0≤ratio N d:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have mass:=mul_le_mul_of_nonneg_left (FermatEleventhAbundance.tail_product
    (fun p=>1/(w p:ℚ)) U (fun p=>one_div_nonneg.mpr (Nat.cast_nonneg _))) nn
  change ratio N d*((∏p∈U,unit (w p))*(1-∑p∈U,1/(w p:ℚ)))≤ratio N d*1 at mass
  rw [←mul_assoc,perf,mul_one] at mass
  linarith only [sums,room,mass]

theorem first {n y m J N d R u:ℕ} (h:Branch n y m) (F:Finset ℕ)
    (subset:F⊆ordinary n {65537,y}) (base:core⊆F) (few:(ordinary n {65537,y}).card≤J)
    (count:J+3≤R+F.card) (num:(∏p∈F,unit p)=ratio N d)
    (heavy:∀p∈({2,65537,y}:Finset ℕ),u<weight n p)
    (room:ratio N d<2*(1-(R:ℚ)/((u:ℚ)+1))) :
    ∃q∈outside n y,q∉F ∧ q≤u ∧ ∀p∈ordinary n {65537,y},p<q → p∈F:=by
  let U:=n.primeFactors\F
  obtain ⟨two,sz,_,perfect⟩:=FermatPrefixComponent.prepare h F subset few count num
  change 2∈U at two
  obtain ⟨t,tm,tu⟩:=gap_cap sz perfect room
  obtain ⟨q,qm,minimal⟩:=exists_min_image U (weight n) ⟨2,two⟩
  have bound:weight n q≤u:=(minimal t tm).trans tu
  obtain ⟨qn,off⟩:=mem_sdiff.mp qm
  have special:q∉({2,65537,y}:Finset ℕ):=fun hs=>(not_lt_of_ge bound) (heavy q hs)
  have b:q≠2:=fun e=>special (e ▸ (by simp))
  have z:q≠65537:=fun e=>special (e ▸ (by simp))
  have yy:q≠y:=fun e=>special (e ▸ (by simp))
  have oq:q∈ordinary n {65537,y}:=mem_filter.mpr ⟨mem_erase.mpr ⟨b,qn⟩,by simp [z,yy]⟩
  have known {p:ℕ} (pm:p∈ordinary n {65537,y}): weight n p=p:=by
    have no:=(mem_filter.mp pm).2
    simp only [weight,simple h (mem_of_mem_erase (mem_filter.mp pm).1) (prime pm).2
      (fun e=>no (by simp [e])) (fun e=>no (by simp [e])),pow_one]
  refine ⟨q,mem_sdiff.mpr ⟨oq,fun v=>off (base v)⟩,off,(known oq) ▸ bound,?_⟩
  intro p pm smallP
  by_contra missing
  have lb:=minimal p (mem_sdiff.mpr ⟨mem_of_mem_erase (mem_filter.mp pm).1,missing⟩)
  rw [known oq,known pm] at lb
  exact (not_le_of_gt smallP) lb

end FermatNextOrdinaryPrefix
#print axioms FermatNextOrdinaryPrefix.first
