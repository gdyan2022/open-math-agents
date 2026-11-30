import FermatLargestOrdinarySource
import FermatRank58Count

/-! Count 2 and the two distinct repeated odd primes in addition to the ordinary primes. -/
namespace FermatDistinctPrimeCount
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior
theorem exact_count {n u m:ℕ} (h:Branch n u m) (ne:65537≠u):
    n.primeFactors.card=(ordinary n {65537,u}).card+3:=by
  let A:=ordinary n {65537,u}
  let S:Finset ℕ:={2,65537,u}
  have repeated {p:ℕ} (pm:p∈({65537,u}:Finset ℕ)):p∈n.primeFactors:=by
    obtain ⟨pp,_,sq⟩:=(h.repeats p).mp pm
    exact Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by decide : (2:ℕ)≠0)).trans sq,h.perfect.2.ne'⟩
  have u2:u≠2:=((h.repeats u).mp (by simp)).2.1
  have dis:Disjoint A S:=by
    apply disjoint_left.mpr
    intro p pm hit
    obtain ⟨od,off⟩:=mem_filter.mp pm
    simp only [S,mem_insert,mem_singleton] at hit
    rcases hit with rfl|rfl|rfl
    · exact ne_of_mem_erase od rfl
    · exact off (by simp)
    · exact off (by simp)
  have eq:A∪S=n.primeFactors:=by
    ext p
    constructor
    · intro hit
      rcases mem_union.mp hit with pm|sp
      · exact mem_of_mem_erase (mem_filter.mp pm).1
      · simp only [S,mem_insert,mem_singleton] at sp
        rcases sp with rfl|rfl|rfl
        · exact binary h
        · exact repeated (by simp)
        · exact repeated (by simp)
    · intro hp
      by_cases sp:p∈S
      · exact mem_union_right _ sp
      · have off:p∉({65537,u}:Finset ℕ):=fun a=>sp (mem_insert_of_mem a)
        have nt:p≠2:=fun e=>sp (e ▸ mem_insert_self _ _)
        exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨nt,hp⟩,off⟩)
  have count:S.card=3:=by simp [S,ne,u2.symm]
  rw [←eq,card_union_of_disjoint dis,count]

theorem bound {n u m:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)):
    max 61 (53+8*(m.primeFactorsList.length-2))≤n.primeFactors.card:=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  have total:=exact_count h (by decide)
  have low:=FermatRank58Midwindow.count h bad
  have grow:=FermatMultiplierConsequences.ordinary_bound h bad
  omega
end FermatDistinctPrimeCount
#print axioms FermatDistinctPrimeCount.exact_count
#print axioms FermatDistinctPrimeCount.bound
