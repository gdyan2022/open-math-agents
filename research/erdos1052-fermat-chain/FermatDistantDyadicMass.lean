import FermatPrefixDyadicBudget

/-! A prefix with denominator at most (2^D) can account for at most
(D+1) powers of 2 in ordinary prime successors. -/
namespace FermatDistantDyadicMass
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open FermatWindowRankByPrefix FermatAdaptiveSeparation
open FermatFixed8039Phase (y)
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatDyadicMass18 (cost)

theorem balance {n m W D:ℕ} (h:Branch n y m) (wide:19423≤W)
    (frac:∃N d:ℕ,0<d ∧ d≤2^D ∧ (∏p∈smallPrimes n y W,unit p)=ratio N d):
    n.factorization 2 ≤ D+2+∑p∈far n y W,cost p:=by
  let P:=ordinary n {65537,y}
  obtain ⟨N,d,dp,cap,eq⟩:=frac
  have budget:=FermatPrefixDyadicBudget.bound h (filter_subset (·≤W) P) dp cap eq
  have ey:Even (n.factorization y):=even_iff_two_dvd.mpr
    ((by decide : 2∣65536).trans (FermatFixed8039Higher.partner_phase h))
  have ez:Even (n.factorization 65537):=even_iff_two_dvd.mpr
    ((by decide : 2∣1024).trans (FermatFixed8039Higher.fixed_phase h))
  have mass:=FermatFourOutside.mass h.perfect (Nat.dvd_of_mem_primeFactors (binary h)) (by decide : 65537≠y)
    h.repeats ez ey (base h)
  change n.factorization 2=37+∑p∈P\core,cost p at mass
  have sum:=sum_sdiff (base h) (f:=cost)
  have cc:(∑p∈core,cost p)=36:=by decide +kernel
  change (∑p∈P\core,cost p)+(∑p∈core,cost p)=∑p∈P,cost p at sum
  have split:=sum_filter_add_sum_filter_not P (fun p=>p≤W) cost
  have far_eq:P.filter (fun p=>¬p≤W)=far n y W:=by
    ext p
    constructor
    · intro hp
      obtain ⟨pm,gt⟩:=mem_filter.mp hp
      have off:p∉core:=fun pc=>gt (((by decide : ∀q∈core,q≤19423) p pc).trans wide)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨pm,off⟩,by omega⟩
    · intro hp
      obtain ⟨pm,gt⟩:=mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_sdiff.mp pm).1,by omega⟩
  rw [far_eq] at split
  change (∑p∈P.filter (·≤W),cost p)≤D+1 at budget
  omega

theorem smooth {n m W L J K H:ℕ} (h:Branch n y m) (wide:19423≤W)
    (b2:W+1<2^L) (bz:W+1<65537^J) (bp:W+1<y^K) (size:FermatSmoothParityCount.count L J K≤H):
    n.factorization 2≤L*H+2+∑p∈far n y W,cost p:=by
  apply balance h wide
  apply FermatPureWindowDenominator.from_children h (by omega) ((FermatSmoothParityCount.size L J K).trans size) (by omega : W≤2^L)
  intro p hp missing
  obtain ⟨pm,cap⟩:=mem_filter.mp hp
  rcases FermatSmoothWindowRank.grid_or_child h pm cap b2 bz bp with small|⟨q,qm,lt,hit⟩
  · exact False.elim (missing (FermatSmoothParityCount.shrink (prime pm).1 (FermatSmoothExponentCount.shrink small cap b2)))
  · exact ⟨q,mem_filter.mpr ⟨qm,lt.trans cap⟩,hit⟩

set_option maxRecDepth 16000 in
set_option exponentiation.threshold 6000 in
theorem at1577 {n u m:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)):
    ∃p∈outside n u,10^1577<p:=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  have a:198529729136≤n.factorization 2:=by by_contra! v; exact bad (FermatLastBinaryPeriod.squarefree_below h v)
  have sz:FermatSmoothParityCount.count 5239 328 255≤37854379:=by
    rw [FermatSmoothCountArithmetic.count_eq]
    decide +kernel
  have mass:=smooth (W:=10^1577) h (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) sz
  by_contra! cap
  have empty:far n y (10^1577)=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨mp,gt⟩:=mem_filter.mp hp
    exact (not_le_of_gt gt) (cap p mp)
  rw [empty,sum_empty] at mass
  omega
end FermatDistantDyadicMass
#print axioms FermatDistantDyadicMass.balance
#print axioms FermatDistantDyadicMass.smooth
#print axioms FermatDistantDyadicMass.at1577
