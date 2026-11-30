import BinaryNineWindowSelection
import FermatMultiplierWindowAmplification
import FermatSmoothWindowScaling
import FermatRank58Count

/-! Factor-count and size requirements as the odd multiplier acquires extra factors. -/
namespace FermatMultiplierConsequences
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatWindowRankByPrefix
open FermatFixedPoolActual FermatNineWindowBoxes
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

set_option maxRecDepth 14000 in
theorem twelve_small {n m:ℕ} (h:Branch n 1543489 m) (bad:¬Squarefree (seed n)):
    12≤((outside n 1543489).filter (·≤100000000000000)).card:=by
  obtain ⟨i,box⟩:=selection h bad
  have small:∀i:Fin 9,∀p∈(boxes i).1,p≤100000000000000:=by decide +kernel
  have cnt:∀i:Fin 9,12≤(boxes i).1.card:=by decide +kernel
  have sub:(boxes i).1⊆(outside n 1543489).filter (·≤100000000000000):=by
    intro p mp
    have inside:=box.lower mp
    rw [←restrict_selected] at inside
    exact mem_filter.mpr ⟨FermatRank56Midwindow.legal h (mem_inter.mp inside).1,small i p mp⟩
  exact (cnt i).trans (card_le_card sub)

theorem ordinary_bound {n u m:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)):
    50+8*(m.primeFactorsList.length-2)≤(ordinary n {65537,u}).card:=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  have large:=FermatMultiplierWindowAmplification.at14 h bad
  change 27+8*(m.primeFactorsList.length-2)≤((outside n 1543489).filter (fun p=>100000000000000<p)).card at large
  have small:=twelve_small h bad
  have split:=card_filter_add_card_filter_not (s:=outside n 1543489) (p:=fun p=>p≤100000000000000)
  simp only [Nat.not_le] at split
  obtain ⟨k,even⟩:=FermatOutsideParity.even_card h.perfect
    (Nat.dvd_of_mem_primeFactors (FermatK4CutoffPrimes.binary h)) h.repeats
    (by decide) (by decide) (by decide) (base h)
  have coreSize:core.card=10:=by decide +kernel
  have size:=card_sdiff_add_card_eq_card (base h)
  change (outside n 1543489).card+core.card=(ordinary n {65537,1543489}).card at size
  change (outside n 1543489).card=k+k at even
  omega

theorem nonminimal {n u m:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)) (extra:m≠12408108071):
    65713340344016≤n.factorization 2 ∧ 34≤(far n u 1000000000000000000).card ∧
    ∃p∈outside n u,10^6308<p:=by
  obtain ⟨t,eq,tp,_,count⟩:=FermatLastBinaryPeriod.decomposition h bad
  have nz:t≠1:=fun ht=>extra (by simpa [ht] using eq)
  have len:0<t.primeFactorsList.length:=by
    obtain ⟨p,pp,pd⟩:=Nat.exists_prime_and_dvd nz
    have mem:= (Nat.mem_primeFactorsList tp.ne').mpr ⟨pp,pd⟩
    exact List.length_pos_of_mem mem
  have k:1 ≤ m.primeFactorsList.length-2:=by omega
  have low:=FermatMultiplierCofactorGap.growth h bad
  have one:331≤(331:ℕ)^(m.primeFactorsList.length-2):=by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<(331:ℕ)) k
  have far:=FermatMultiplierWindowAmplification.at18 h bad
  obtain ⟨p,pm,large⟩:=FermatSmoothWindowScaling.farthest h bad
  have f:4≤(4:ℕ)^(m.primeFactorsList.length-2):=by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<(4:ℕ)) k
  refine ⟨by omega,by omega,p,pm,?_⟩
  exact (Nat.pow_le_pow_right (by decide : 0<(10:ℕ)) (by omega : 6308≤1577*4^(m.primeFactorsList.length-2))).trans_lt large
end FermatMultiplierConsequences
#print axioms FermatMultiplierConsequences.twelve_small
#print axioms FermatMultiplierConsequences.ordinary_bound
#print axioms FermatMultiplierConsequences.nonminimal
