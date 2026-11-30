import FermatFixed8039MixedCount
import BinaryLastPeriod

/-! Count all ordinary binary roots, retaining the excess multiplicity of three
specific index classes alongside a primitive divisor for every other index. -/
namespace FermatFixed8039RankCount
open Finset FermatFixed8039Phase FermatK4MultiplierWindow FermatK4CutoffPrimes
open FermatBinaryPartition FermatFixed8039BinaryBlocks FermatPrimitiveBinaryLayers
open FermatOddSources FermatBand7933 FermatActualExterior

private def specials : Finset ℕ := {1,8039,y,8039*y}

private theorem picked {n m d:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (hd:d∈m.divisors) (outsideIndex:d∉specials) : pick d∈roots n y ∧ rank (pick d)=d := by
  obtain ⟨pp,nt,div,ord⟩:=FermatPrimitiveBinaryLayers.layer h hd
  have pos:=Nat.pos_of_mem_divisors hd
  have test:pick d∣65536^d+1 := by
    unfold pick
    rw [dif_pos (show 1≤d from pos)]
    exact (even_base (z:=65536) (by decide) (by decide) pos).choose_spec.2.2.1
  have r:rank (pick d)=d:=FermatSymbolicMixedRoots.signed_order
    (h.odd.of_dvd_nat (Nat.dvd_of_mem_divisors hd)) test ord
  have rz:rank 65537=1 := by
    rw [rank,show -(65536:ZMod 65537)=1 by decide +kernel,orderOf_one]
  have ry:rank y=8039 := by
    have per:=(FermatLastBinaryPeriod.data h bad).2.1
    unfold FermatGlobalPartnerPeriod.period at per
    rw [show (2:ZMod y)^16=65536 by norm_num1] at per
    exact per
  have z:pick d≠65537:=by
    intro eq
    rw [eq,rz] at r
    exact outsideIndex (by simp [specials,←r])
  have u:pick d≠y:=by
    intro eq
    rw [eq,ry] at r
    exact outsideIndex (by simp [specials,←r])
  have mem:=FermatOddSources.member h.perfect (binary h) pp nt
    (by simpa only [seed,shift,add_comm] using div)
  have simple:pick d∈ordinary n {65537,y}:=mem_filter.mpr ⟨mem,by simp [z,u]⟩
  exact ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨simple,fun c=>base_free h c div⟩,div⟩,r⟩

theorem count {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    m.divisors.card+2≤(roots n y).card:=by
  classical
  let A:=pool n 8039
  let B:=pool n y
  let C:=pool n (8039*y)
  let U:=A∪(B∪C)
  have pools {i j:ℕ} (ne:i≠j):Disjoint (pool n i) (pool n j):=
    disjoint_left.mpr (fun _ a b=>ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))
  have ab:Disjoint A B:=pools (by decide)
  have ac:Disjoint A C:=pools (by decide)
  have bc:Disjoint B C:=pools (by decide)
  have us:U⊆roots n y:=union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _))
  obtain ⟨first,second⟩:=blocks h bad
  have third:=FermatFixed8039MixedCount.mixed h bad
  have six:6≤U.card:=by
    dsimp only [U]
    rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨ab,ac⟩),card_union_of_disjoint bc]
    change 2≤A.card at first
    change 2≤B.card at second
    change 2≤C.card at third
    omega
  have rest:(m.divisors\specials).card≤(roots n y\U).card:=by
    apply card_le_card_of_injOn pick
    · intro d hd
      obtain ⟨inDiv,other⟩:=mem_sdiff.mp hd
      obtain ⟨mem,order⟩:=picked h bad inDiv other
      refine mem_sdiff.mpr ⟨mem,?_⟩
      intro hit
      rcases mem_union.mp hit with a|more
      · have eq:=order.symm.trans (mem_filter.mp a).2
        exact other (by simp [specials,eq])
      rcases mem_union.mp more with b|c
      · have eq:=order.symm.trans (mem_filter.mp b).2
        exact other (by simp [specials,eq])
      · have eq:=order.symm.trans (mem_filter.mp c).2
        exact other (by simp [specials,eq])
    · intro i hi j hj same
      have a:=(picked h bad (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2).2
      have b:=(picked h bad (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2).2
      exact a.symm.trans ((congrArg rank same).trans b)
  have split:=card_sdiff_add_card_eq_card us
  have cover:=card_le_card_sdiff_add_card (s:=m.divisors) (t:=specials)
  have four:specials.card=4:=by decide +kernel
  omega

end FermatFixed8039RankCount
#print axioms FermatFixed8039RankCount.count
