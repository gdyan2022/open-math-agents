import FermatRankBatchCertificate
import FermatOrdinaryRejectTree

/-! Repeated failed modular tests can be read from a verified search tree
when checking a batch of ordinary-prime certificates. -/
namespace FermatRankMemoCertificate
open FermatNextOrdinaryState (options)
open FermatRankNodeCertificate
open FermatRankBatchCertificate (Key verify)
open FermatOrdinaryRejectTree

def coveredFast (tree:Tree) (xs:List ℕ) (lo hi:ℕ) (cs:List ℕ) : Bool :=
  (options lo hi xs).all fun p=>cs.contains p || tree.has p || !FermatOrdinaryModTest.passes p

theorem covered_of_fast {t:Tree} (good:t.good=true) {xs cs:List ℕ} {lo hi:ℕ}
    (pass:coveredFast t xs lo hi cs=true) : covered xs lo hi cs=true := by
  apply List.all_eq_true.mpr
  intro p pm
  have ok:=List.all_eq_true.mp pass p pm
  rcases Bool.or_eq_true_iff.mp ok with stub|bad
  · rcases Bool.or_eq_true_iff.mp stub with allowed | hit
    · exact Bool.or_eq_true_iff.mpr (Or.inl allowed)
    · simp [failed good hit]
  · exact Bool.or_eq_true_iff.mpr (Or.inr bad)

abbrev Coverage := List ℕ → ℕ → ℕ → List ℕ → Bool

def rowUsing (f:Coverage) (j a:ℕ) (r:Row) : Bool := decide (Common j r) &&
  match r.act with
  | .terminal steps=>decide (EndTest j a r steps)
  | .branch wide hi cut cs=>decide (BranchTest r wide hi) && cutOK j a r cut &&
      f r.xs r.lo (hiAfter hi cut) cs

theorem row_of_using {f:Coverage} (valid:∀{xs cs:List ℕ} {lo hi:ℕ}, f xs lo hi cs=true → covered xs lo hi cs=true) {j a:ℕ} {r:Row}
    (pass:rowUsing f j a r=true) : check j a r=true := by
  obtain ⟨common,act⟩:=Bool.and_eq_true_iff.mp pass
  apply Bool.and_eq_true_iff.mpr
  refine ⟨common,?_⟩
  cases tag:r.act with
  | terminal s=>simpa only [tag] using act
  | branch wide hi cut cs=>
    rw [tag] at act
    obtain ⟨head,cover⟩:=Bool.and_eq_true_iff.mp act
    simpa only [tag] using Bool.and_eq_true_iff.mpr ⟨head,valid cover⟩

def batchUsing (f:Coverage) (j a:ℕ) (done_:List Key) : List Row → Bool
  | []=>true
  | r::rs=>rowUsing f j a r &&
    (children r).all (fun p=>done_.contains (p::r.xs,p)) &&
    batchUsing f j a ((r.xs,r.last)::done_) rs

theorem using_valid {f:Coverage} (valid:∀{xs cs:List ℕ} {lo hi:ℕ}, f xs lo hi cs=true → covered xs lo hi cs=true) {j a:ℕ} {done_:List Key} {rs:List Row}
    (pass:batchUsing f j a done_ rs=true) : verify j a done_ rs=true := by
  induction rs generalizing done_ with
  | nil=>rfl
  | cons r rs ih=>
    obtain ⟨head,rest⟩:=Bool.and_eq_true_iff.mp pass
    obtain ⟨row,cs⟩:=Bool.and_eq_true_iff.mp head
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨row_of_using valid row,cs⟩,ih rest⟩

abbrev batchFast (t:Tree) := batchUsing (coveredFast t)

theorem verified {t:Tree} (good:t.good=true) {j a:ℕ} {done_:List Key} {rs:List Row}
    (pass:batchFast t j a done_ rs=true) : verify j a done_ rs=true :=
  using_valid (fun h=>covered_of_fast good h) pass

end FermatRankMemoCertificate
#print axioms FermatRankMemoCertificate.verified
