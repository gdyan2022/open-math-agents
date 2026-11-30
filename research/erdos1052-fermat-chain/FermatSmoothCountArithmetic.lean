import FermatSmoothParityCount
import Mathlib.Algebra.BigOperators.Intervals

/-! Sum the admissible dyadic exponents in one arithmetic progression
per fixed-base exponent. No list of possible ordinary primes is needed. -/
namespace FermatSmoothCountArithmetic
open Finset

def row (A K:ℕ):ℕ:=
  let n:=min K ((A+9)/10)
  n*A-10*(n*(n-1)/2)
def total (L J K:ℕ):ℕ:=1+∑j∈range J,row ((L+1)/2-8*j) K

theorem row_sum (A K:ℕ) : (∑k∈range K,(A-10*k))=row A K:=by
  let n:=min K ((A+9)/10)
  have low:n≤K:=min_le_left _ _
  have high:n≤(A+9)/10:=min_le_right _ _
  have inc:range n⊆range K:=fun k h=>mem_range.mpr ((mem_range.mp h).trans_le low)
  have eq:(∑k∈range n,(A-10*k))=∑k∈range K,(A-10*k):=by
    apply sum_subset inc
    intro k hk miss
    have u:=mem_range.mp hk
    have v:¬k<n:=fun e=>miss (mem_range.mpr e)
    dsimp only [n] at v
    omega
  have s:(∑k∈range n,(A-10*k))+(∑k∈range n,10*k)=n*A:=by
    rw [←sum_add_distrib]
    calc (∑k∈range n,(A-10*k+10*k)) = ∑_k∈range n,A:=by
           apply sum_congr rfl
           intro k mk
           have:=mem_range.mp mk
           omega
         _ = n*A:=by simp
  rw [←mul_sum,sum_range_id] at s
  rw [←eq]
  change (∑k∈range n,(A-10*k))=n*A-10*(n*(n-1)/2)
  omega

theorem count_eq (L J K:ℕ):FermatSmoothParityCount.count L J K=total L J K:=by
  unfold FermatSmoothParityCount.count total
  congr 1
  apply sum_congr rfl
  intro j _
  rw [←row_sum]
  apply sum_congr rfl
  intro k _
  omega
end FermatSmoothCountArithmetic
#print axioms FermatSmoothCountArithmetic.count_eq
