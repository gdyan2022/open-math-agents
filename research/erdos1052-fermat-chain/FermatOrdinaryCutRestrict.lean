import FermatOrdinaryCutSuccessor

/-! If a product comparison cuts the upper endpoint after a successor is
chosen, the modular candidate list can be formed at the smaller endpoint. -/
namespace FermatOrdinaryCutRestrict
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatFixed8039Phase (y)
open FermatNextOrdinaryState (State fixed fixed_core knownSet admit)
open FermatOrdinaryCutSuccessor (possible)

theorem shorter {n m p lo hi cap : ℕ} {xs : List ℕ} (h : Branch n y m)
    (st : State n (p::xs) p) (prior : ∀ q ∈ xs, q < lo)
    (bound : p ≤ cap) (pm : p ∈ possible xs lo hi) :
    p ∈ possible xs lo cap := by
  obtain ⟨orig,tests⟩ := List.mem_filter.mp pm
  have av : (decide (lo≤p) && admit p) = true := (List.mem_filter.mp orig).2
  obtain ⟨lower,admitted⟩ := Bool.and_eq_true_iff.mp av
  have low := of_decide_eq_true lower
  have po := st.legal p (List.mem_cons_self)
  have fixedMem : ∀ q ∈ fixed++xs, q ∈ ordinary n {65537,y} := by
    intro q qm
    rcases List.mem_append.mp qm with c | x
    · exact (FermatBinaryPartition.base h) (fixed_core ▸ List.mem_toFinset.mpr c)
    · exact (mem_sdiff.mp (st.legal q (List.mem_cons_of_mem p x))).1
  have fresh : p ∉ fixed++xs := by
    intro qm
    rcases List.mem_append.mp qm with c | x
    · exact (mem_sdiff.mp po).2 (fixed_core ▸ List.mem_toFinset.mpr c)
    · exact (not_lt_of_ge low) (prior p x)
  have previous (q:ℕ) (less:q<p) (ordinaryQ:q∈ordinary n {65537,y}) (outsideQ:q∉core) :
      q∈xs := by
    exact (List.mem_cons.mp (st.covered q (mem_sdiff.mpr ⟨ordinaryQ,outsideQ⟩) less.le)).resolve_left less.ne
  obtain ⟨i,j,k,d,ip,form,hit⟩ := FermatNextOrdinaryShape.shape h (by decide) po bound
    (fixed++xs) xs fixedMem fresh (fun q mem => List.mem_append_right _ mem) previous
  exact List.mem_filter.mpr ⟨FermatNextOrdinaryCandidates.contains ip (by decide) ⟨low,bound⟩ admitted form hit,tests⟩

end FermatOrdinaryCutRestrict
#print axioms FermatOrdinaryCutRestrict.shorter
