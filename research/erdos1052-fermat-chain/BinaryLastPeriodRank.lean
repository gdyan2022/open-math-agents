import BinaryLastPeriod
import MultiplierRankGrowth
import BinaryFixedPartnerPhase

/-! The size forced by period 8039 gives unconditional lower bounds
on the ordinary-prime count of a ramified low-branch configuration. -/
namespace FermatLastBinaryRank
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior (ordinary)

private theorem exponential (i : ℕ) :
    (7*(4+i)+140)*2^(7*(4+i)+17)<198529729136*193^(4+i-2) := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    let k:=4+i
    change (7*(k+1)+140)*2^(7*(k+1)+17)<198529729136*193^(k+1-2)
    change (7*k+140)*2^(7*k+17)<198529729136*193^(k-2) at ih
    have kl : 4≤k := by dsimp only [k]; omega
    have cf : (7*(k+1)+140)*128 ≤ (7*k+140)*193 := by omega
    rw [show 7*(k+1)+17=(7*k+17)+7 by omega,pow_add,show k+1-2=k-2+1 by omega,pow_succ 193]
    calc _=((7*(k+1)+140)*128)*2^(7*k+17) := by ring
         _≤((7*k+140)*193)*2^(7*k+17) := Nat.mul_le_mul_right _ cf
         _=((7*k+140)*2^(7*k+17))*193 := by ring
         _<(198529729136*193^(k-2))*193 := Nat.mul_lt_mul_of_pos_right ih (by decide)
         _=_ := by ring

theorem count {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    7*m.primeFactorsList.length+30 ≤ (ordinary n {65537,y}).card := by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  have y4:=FermatFixedPartnerPhase.phase8039 h
  have a:=FermatPeriodFrontier.exponent_lower h bad
  have al : 48≤n.factorization 2 := by omega
  have test : FermatRamifiedRank.WindowTest := fun _=>FermatBinaryLiftTable.window
  have growth:=FermatLastBinaryPeriod.growth h bad
  obtain ⟨t,_,_,_,eq⟩:=FermatLastBinaryPeriod.decomposition h bad
  let k:=m.primeFactorsList.length
  change 198529729136*193^(k-2)≤n.factorization 2 at growth
  change 7*k+30≤_
  by_cases k2 : k=2
  · have lower:=FermatRamifiedRank.ramified_count (J:=42) (b:=115) (u:=39) (threshold:=198529729135)
      h (by decide) y4 al test (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun s=>FermatLastBinaryPeriod.squarefree_below h (by omega)) bad
    omega
  by_cases k3 : k=3
  · have lower:=FermatRamifiedRank.ramified_count (J:=50) (b:=116) (u:=47) (threshold:=38316237723247)
      h (by decide) y4 al test (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun cap=>False.elim (by rw [k3] at growth; omega)) bad
    omega
  have kl : 4≤k := by change k=2+_ at eq; omega
  obtain ⟨i,ki⟩:=Nat.exists_eq_add_of_le kl
  have strict := exponential i
  rw [←ki] at strict
  have ord : ({65537,1543489}:Finset ℕ)={1543489,65537} := pair_comm _ _
  have zd:=FermatLowDirectPhase.divisible h.perfect (ord ▸ h.repeats) h.lower h.upper (ord ▸ base h)
  have ey:=even_iff_two_dvd.mpr ((by decide : 2∣4).trans y4)
  have ez:=even_iff_two_dvd.mpr ((by decide : 2∣128).trans zd)
  by_contra! few
  have cap:=FermatMultiplierRank.budget (J:=7*k+29) h (by decide) ey ez al test (by omega) (by omega)
  rw [show 7*k+29+111=7*k+140 by omega,show 7*k+29-12=7*k+17 by omega] at cap
  exact (not_lt_of_ge growth) (cap.trans_lt strict)

end FermatLastBinaryRank
