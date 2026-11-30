import FermatReducedThreeWindows
import FermatDistantOrdinaryPrimes
import BinaryRank56Count

/-! Any extra prime factor of the odd multiplier, counted with multiplicity,
raises the large-prime requirement. All statements allow the partner to vary. -/
namespace FermatMultiplierWindowGrowth
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatWindowRankByPrefix
open FermatActualExterior FermatBand7933

private theorem scale (t:ℕ):2*((25+7*t)+2)≤2^(6+t):=by
  induction t with
  | zero => decide
  | succ t ih =>
    have b:64≤2^(6+t):=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 6≤6+t)
    rw [show 6+(t+1)=(6+t)+1 by omega,pow_succ]
    omega

private theorem amplify (t:ℕ):(1566+t)*128^t≤1566*193^t:=by
  induction t with
  | zero => decide
  | succ t ih =>
    have step:(1566+(t+1))*128≤(1566+t)*193:=by omega
    calc (1566+(t+1))*128^(t+1)=((1566+(t+1))*128)*128^t:=by rw [pow_succ]; ring
         _ ≤ ((1566+t)*193)*128^t:=Nat.mul_le_mul_right _ step
         _ = ((1566+t)*128^t)*193:=by ring
         _ ≤ (1566*193^t)*193:=Nat.mul_le_mul_right _ ih
         _ = 1566*193^(t+1):=by rw [pow_succ]; ring

theorem above18 {n y m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    25+7*(m.primeFactorsList.length-2) ≤ (far n y 1000000000000000000).card:=by
  have forced: y=1543489:=(FermatLastBinaryPeriod.data h bad).1
  subst y
  let t:=m.primeFactorsList.length-2
  have frm:=FermatPureWindowDenominator.reduced (W:=1000000000000000000) (K:=26) (L:=60)
    h (by decide) (by decide) (by decide +kernel) (by decide)
  apply reduced h (by decide) frm (scale t)
  have lower:=FermatLastBinaryPeriod.growth h bad
  change 198529729136*193^t ≤ n.factorization 2 at lower
  apply lt_of_lt_of_le _ lower
  change (1560+(6+t))*2^((25+7*t)+1)<198529729136*193^t
  calc (1560+(6+t))*2^(25+7*t+1)=2^26*((1566+t)*128^t):=by
         rw [show 25+7*t+1=26+7*t by omega,pow_add,pow_mul]
         ring
       _ ≤ 2^26*(1566*193^t):=Nat.mul_le_mul_left _ (amplify t)
       _ = (2^26*1566)*193^t:=by ring
       _ < 198529729136*193^t:=Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) _)

theorem squarefree_of_rank {n y m:ℕ} (h:Branch n y m) (small:(ordinary n {65537,y}).card<56) :
    Squarefree (seed n):=by
  by_contra bad
  have forced:y=1543489:=(FermatLastBinaryPeriod.data h bad).1
  subst y
  exact (not_le_of_gt small) (FermatRank56Midwindow.count h bad)

theorem squarefree_of_prime_bound {n y m:ℕ} (h:Branch n y m) (cap:∀p∈n.primeFactors,p≤10^1100) :
    Squarefree (seed n):=by
  by_contra bad
  have forced:y=1543489:=(FermatLastBinaryPeriod.data h bad).1
  subst y
  obtain ⟨p,mp⟩:=card_pos.mp (FermatDistantOrdinaryPrimes.at1100 h bad)
  have pm:=mem_filter.mp mp
  have po: p∈ordinary n {65537,1543489}:=(mem_sdiff.mp pm.1).1
  exact (not_le_of_gt pm.2) (cap p (mem_of_mem_erase (mem_filter.mp po).1))
end FermatMultiplierWindowGrowth
#print axioms FermatMultiplierWindowGrowth.above18
#print axioms FermatMultiplierWindowGrowth.squarefree_of_rank
#print axioms FermatMultiplierWindowGrowth.squarefree_of_prime_bound
