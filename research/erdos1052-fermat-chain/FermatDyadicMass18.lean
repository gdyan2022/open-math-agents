import FermatLargeWindowMultiplicity
import LowIndexTwenty

/-! Almost the entire binary valuation must come from successors of
ordinary primes above the wide cutoff. The small list bounds the lost mass. -/
namespace FermatDyadicMass18
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition FermatFixed8039Phase
open FermatActualExterior FermatBand7933 FermatOddSources
open FermatSource8039Window (w)

def cost (p:ℕ):ℕ:=(p+1).factorization 2
def bits (p:ℕ):ℕ:=(p ^^^ (p+1)).log2
set_option maxRecDepth 16000 in
private theorem capData:∀p∈w.pool,¬(2^(bits p+1))∣p+1:=by decide +kernel
set_option maxRecDepth 16000 in
private theorem weightData:(∑p∈w.pool.toFinset,bits p)=7248:=by decide +kernel

private theorem small {n m:ℕ} (h:Branch n y m):
    (∑p∈(outside n y).filter (·≤1000000000000000000),cost p) ≤ 7248:=by
  let S:=(outside n y).filter (·≤1000000000000000000)
  have inc:S⊆w.pool.toFinset:=fun p hp=>List.mem_toFinset.mpr (FermatSource8039Window.complete h p (mem_filter.mp hp).1 (mem_filter.mp hp).2)
  calc (∑p∈S,cost p) ≤ ∑p∈S,bits p:=by
         apply sum_le_sum
         intro p hp
         by_contra! lt
         exact capData p (List.mem_toFinset.mp (inc hp)) ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_pos p).ne').mpr lt)
       _ ≤ ∑p∈w.pool.toFinset,bits p:=sum_le_sum_of_subset_of_nonneg inc (fun _ _ _=>Nat.zero_le _)
       _ = 7248:=weightData

theorem balance {n m:ℕ} (h:Branch n y m):
    n.factorization 2 ≤ 7285+∑p∈(outside n y).filter (fun p=>1000000000000000000<p),cost p:=by
  have ev:Even (n.factorization y):=even_iff_two_dvd.mpr ((by decide : 2∣65536).trans (FermatFixed8039Higher.partner_phase h))
  have ez:Even (n.factorization 65537):=even_iff_two_dvd.mpr ((by decide : 2∣1024).trans (FermatFixed8039Higher.fixed_phase h))
  have total:=FermatFourOutside.mass h.perfect (Nat.dvd_of_mem_primeFactors (binary h)) (by decide : 65537≠y) h.repeats ez ev (base h)
  change n.factorization 2=37+∑p∈outside n y,cost p at total
  have split:=sum_filter_add_sum_filter_not (outside n y) (fun p=>p≤1000000000000000000) cost
  simp only [Nat.not_le] at split
  have lo:=small h
  omega

theorem mass {n y m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)):
    198529721851 ≤ ∑p∈(outside n y).filter (fun p=>1000000000000000000<p),cost p:=by
  have ey:y=1543489:=(FermatLastBinaryPeriod.data h bad).1
  subst y
  have hi:198529729136≤n.factorization 2:=by by_contra! t; exact bad (FermatLastBinaryPeriod.squarefree_below h t)
  have q:=balance h
  change n.factorization 2≤7285+∑p∈(outside n 1543489).filter (fun p=>1000000000000000000<p),cost p at q
  omega

theorem heavy {n y m K V:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (num:((outside n y).filter (fun p=>1000000000000000000<p)).card≤K)
    (budget:K*V<198529721851):
    ∃p∈outside n y,1000000000000000000<p ∧ V<cost p:=by
  by_contra! empty
  let F:=(outside n y).filter (fun p=>1000000000000000000<p)
  have high:(∑p∈F,cost p)≤ ∑_p∈F,V:=sum_le_sum (fun p hp=>empty p (mem_filter.mp hp).1 (mem_filter.mp hp).2)
  have lim:F.card*V≤K*V:=Nat.mul_le_mul_right _ num
  have hh:(∑p∈F,cost p)≤F.card*V:=by simpa using high
  have big:=mass h bad
  change 198529721851≤∑p∈F,cost p at big
  exact (not_le_of_gt budget) (big.trans (hh.trans lim))
end FermatDyadicMass18
#print axioms FermatDyadicMass18.balance
#print axioms FermatDyadicMass18.mass
#print axioms FermatDyadicMass18.heavy
