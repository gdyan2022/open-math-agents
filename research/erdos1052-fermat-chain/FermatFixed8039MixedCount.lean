import FermatSymbolicMixedRoots
import FermatFixed8039DivisorCount

/-! The last two binary roots come from the mixed index. The numerical
checks are modular and the specialized conclusion mentions only ranks and
the finite set of ordinary primes. -/
namespace FermatFixed8039MixedCount
open Finset FermatFixed8039Phase FermatK4MultiplierWindow FermatBinaryPartition
open FermatFixed8039BinaryBlocks FermatSymbolicCyclotomicPair FermatActualExterior
open FermatOddSources FermatFixed8039DivisorCount

private theorem c0:cert 20897 65536 8039 y 1 13369=true:=by decide +kernel
private theorem c1:cert 13 65536 8039 y y 12=true:=by decide +kernel

theorem mixed {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    2 ≤ (pool n (8039*y)).card:=
  FermatSymbolicMixedRoots.general h (indices h bad) (by norm_num1) (by decide)
    (by decide) (by decide) (by decide) c0 c1

private theorem distinctPools (n i j:ℕ) (ne:i≠j) : Disjoint (pool n i) (pool n j):=
  Finset.disjoint_left.mpr (fun _ x z=>ne ((mem_filter.mp x).2.symm.trans (mem_filter.mp z).2))

theorem six_binary {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) : 6 ≤ (roots n y).card:=by
  obtain ⟨first,second⟩:=blocks h bad
  have third:=mixed h bad
  let A:=pool n 8039
  let B:=pool n y
  let C:=pool n (8039*y)
  have ab:Disjoint A B:=distinctPools _ _ _ (by decide)
  have ac:Disjoint A C:=distinctPools _ _ _ (by decide)
  have bc:Disjoint B C:=distinctPools _ _ _ (by decide)
  have sub:A∪(B∪C)⊆roots n y:=union_subset (filter_subset _ _)
    (union_subset (filter_subset _ _) (filter_subset _ _))
  have total:=card_le_card sub
  rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨ab,ac⟩),card_union_of_disjoint bc] at total
  change 2 ≤ A.card at first
  change 2 ≤ B.card at second
  change 2 ≤ C.card at third
  omega

theorem eight {n m W:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (cut:∀p∈ordinary n {65537,y},p≤W →
      ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537) :
    8 ≤ ((outside n y).filter (fun p=>W<p)).card:=by
  have pos {q:ℕ} (mem:q∈({65537,y}:Finset ℕ)) :
      0 < (oddPart (n.factorization q)).divisors.card:=by
    obtain ⟨qp,_,sq⟩:=(h.repeats q).mp mem
    have e:2 ≤ n.factorization q:=(qp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp sq
    have v:0 < oddPart (n.factorization q):=Nat.ordCompl_pos 2 (by omega)
    exact card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,v.ne'⟩⟩
  have ay:=pos (q:=y) (by simp)
  have az:=pos (q:=65537) (by simp)
  have six:=six_binary h bad
  have all:=packing h cut
  omega

end FermatFixed8039MixedCount
#print axioms FermatFixed8039MixedCount.mixed
#print axioms FermatFixed8039MixedCount.six_binary
#print axioms FermatFixed8039MixedCount.eight
