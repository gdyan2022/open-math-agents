import FermatMiddleWindowMask
import BinaryRank56Context

/-! The abundance contributed by a certified finite pool, together with
the forest bound for its complement, rules out one exact middle prefix. -/
namespace FermatMiddleWindowMask
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual

def wideGrid : Finset ℕ := {1,65537,1543489,4295098369,101155638593,2382358293121,
  281487861809153,6629437086469441,156132615456270977}
def wideCut (d:ℕ) : ℕ :=
  if d=1 then 60 else if d=65537 then 44 else if d=1543489 then 40
  else if d=4295098369 then 28 else if d=101155638593 then 24
  else if d=2382358293121 then 19 else if d=281487861809153 then 12
  else if d=6629437086469441 then 8 else if d=156132615456270977 then 3 else 0
def wideCost := FermatFixedPoolSmooth.price 65537 1543489 wideGrid wideCut

theorem impossible {n m:ℕ} (h:Branch n 1543489 m) (bad:¬Squarefree (seed n))
    (Y P:List ℕ) (middle:selected n FermatRank56Midwindow.w.pool.toFinset=Y.toFinset)
    (sub:∀r∈Y,r∈P) (clean:∀r∈P,r≠2 ∧ r≠65537 ∧ r≠1543489 ∧ r∉core)
    (keep:∀p∈FermatSource8039Window.w.pool,3000000000000000<p → p+1∣mask Y P → p∈P)
    (gap:FermatRank56Midwindow.repeatFactor*ratio P.toFinset <
      target*(1-budget 1000000000000000000 (slots Y.toFinset P.toFinset) wideCost)) : False := by
  have known : ∀p∈Y,p∈outside n 1543489 := by
    intro p pm
    apply FermatRank56Midwindow.legal h
    rw [middle]
    exact List.mem_toFinset.mpr pm
  have inc:=covered h Y P known sub (by
    intro p pm low
    apply sub
    apply List.mem_toFinset.mp
    rw [←middle]
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (FermatRank56Midwindow.covers
      (FermatSource8039Window.complete h p pm (by omega)) low),mem_of_mem_erase
      (mem_filter.mp (mem_sdiff.mp pm).1).1⟩) keep
  have legal : selected n P.toFinset⊆outside n 1543489 := by
    intro p pm
    obtain ⟨inP,div⟩:=mem_filter.mp pm
    obtain ⟨a,b,c,d⟩:=clean p (List.mem_toFinset.mp inP)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨a,div⟩,by simp [b,c]⟩,d⟩
  have grid : wideGrid⊆rectangle 65537 1543489 4 4:=by decide +kernel
  have ok:=rect_ok (by norm_num1 : Nat.Prime 65537) ((h.repeats 1543489).mp (by simp)).1 4 4
  obtain ⟨a,e,f⟩:=FermatFixed8039Box.powers h bad
  obtain ⟨_,low⟩:=FermatFixedPoolActual.bounds (B:=1000000000000000000) h
    (by decide) a e f P.toFinset legal (fun p pm cap=>List.mem_toFinset.mpr (inc p pm cap))
    wideGrid wideCut (fun p pm=>ok p (grid pm)) (by decide +kernel)
  apply lower_fail (X:=selected n P.toFinset) (Y:=Y.toFinset) (P:=P.toFinset) ?_
    low FermatRank56Midwindow.nonnegative gap
  refine ⟨?_,filter_subset _ _⟩
  intro p pm
  have div:=mem_of_mem_erase (mem_filter.mp (mem_sdiff.mp (known p (List.mem_toFinset.mp pm))).1).1
  exact mem_filter.mpr ⟨List.mem_toFinset.mpr (sub p (List.mem_toFinset.mp pm)),div⟩

end FermatMiddleWindowMask
#print axioms FermatMiddleWindowMask.impossible
