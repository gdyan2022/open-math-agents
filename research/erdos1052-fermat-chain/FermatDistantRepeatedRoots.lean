import FermatPrefixSourceDivisors
import FermatFixed8039Rows

/-! Each of the two repeated odd components has its own large ordinary divisor. -/
namespace FermatDistantRepeatedRoots
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatWindowRankByPrefix
open FermatFixed8039Phase (y)
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatOddSources
open FermatFixed8039Rows (Good)
open FermatSquarefreeRow7933 (half)

theorem source {n m x M W D L E:ℕ} (h:Branch n y m) (rep:x∈({65537,y}:Finset ℕ)) (good:Good n x M)
    (base:2^L≤x) (mult:E∣n.factorization x) (room:D+1≤L*E)
    (frac:∃N d:ℕ,0<d ∧ d≤2^D ∧ (∏p∈smallPrimes n y W,FermatAdaptiveSeparation.unit p)=FermatAdaptiveSeparation.ratio N d):
    ∃p∈(half n x).primeFactors,W<p:=by
  obtain ⟨N,d,dp,cap,eq⟩:=frac
  obtain ⟨_,_,full,labels,_⟩:=good
  obtain ⟨xp,_,sq⟩:=(h.repeats x).mp rep
  have pos:= (xp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp sq
  have xn:=Nat.mem_primeFactors.mpr ⟨xp,(dvd_pow_self x (by decide : 2≠0)).trans sq,h.perfect.2.ne'⟩
  by_contra! small
  have inc:(half n x).primeFactors⊆smallPrimes n y W:=fun p hp=>mem_filter.mpr ⟨(mem_sdiff.mp (labels p hp).1).1,small p hp⟩
  have off:x∉smallPrimes n y W:=fun hp=>(mem_filter.mp (mem_filter.mp hp).1).2 rep
  have src (p:ℕ) (hp:p∈(half n x).primeFactors):p∣shift n x:=by
    change p∣FermatOddSources.shift n x
    rw [full]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem id hp) 2
  have div:=FermatPrefixSourceDivisors.source_product h (filter_subset (·≤W) (ordinary n {65537,y})) xn off inc src dp eq
  have upper:=(Nat.le_of_dvd dp div).trans cap
  have e0:E≤n.factorization x:=Nat.le_of_dvd (by omega) mult
  have lower:2^(D+1)≤x^(n.factorization x):=by
    calc 2^(D+1)≤2^(L*E):=Nat.pow_le_pow_right (by decide) room
         _=(2^L)^E:=pow_mul _ _ _
         _≤x^E:=Nat.pow_le_pow_left base E
         _≤x^(n.factorization x):=Nat.pow_le_pow_right xp.pos e0
  change 1+x^n.factorization x=2*(∏p∈(half n x).primeFactors,p) at full
  rw [pow_succ] at lower
  omega

set_option maxRecDepth 12000 in
theorem fixed {n m:ℕ} (h:Branch n y m):∃p∈(half n 65537).primeFactors,10^40<p:=by
  have sz:FermatSmoothParityCount.count 133 9 7≤909:=by rw [FermatSmoothCountArithmetic.count_eq]; decide +kernel
  have frac:=FermatPrefixSourceDivisors.fraction (W:=10^40) h (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) sz
  exact source (L:=16) (E:=8192) h (by simp) (FermatFixed8039Rows.fixed_refined h) (by decide)
    (FermatFixed8039FixedPhase.phases h).1 (by decide) frac

set_option maxRecDepth 12000 in
theorem partner {n m:ℕ} (h:Branch n y m):∃p∈(half n y).primeFactors,10^75<p:=by
  have sz:FermatSmoothParityCount.count 250 16 13≤5003:=by rw [FermatSmoothCountArithmetic.count_eq]; decide +kernel
  have frac:=FermatPrefixSourceDivisors.fraction (W:=10^75) h (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) sz
  exact source (L:=20) (E:=65536) h (by simp) (FermatFixed8039Rows.rows h).1 (by decide)
    (FermatFixed8039Higher.partner_phase h) (by decide) frac
end FermatDistantRepeatedRoots
#print axioms FermatDistantRepeatedRoots.source
#print axioms FermatDistantRepeatedRoots.fixed
#print axioms FermatDistantRepeatedRoots.partner
