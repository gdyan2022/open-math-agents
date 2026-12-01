import FermatRankNodeCertificate

/-! A batch checks a finite list of ordinary-prime certificates in dependency
order. Only states used by another batch need a separate declaration. -/
namespace FermatRankBatchCertificate
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior
open FermatNextOrdinaryState (State)
open FermatFixed8039Phase (y)
open FermatRankNodeCertificate (Row children check no_state)

abbrev Key := List ℕ × ℕ

def verify (j a:ℕ) (done_:List Key) : List Row → Bool
  | []=>true
  | r::rs=>check j a r &&
    (children r).all (fun p=>done_.contains (p::r.xs,p)) &&
    verify j a ((r.xs,r.last)::done_) rs

theorem sound {n m j a:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (few:(ordinary n {65537,y}).card≤j) {done_:List Key} (rs:List Row)
    (earlier:∀k∈done_,State n k.1 k.2 → False) (checks:verify j a done_ rs=true) :
    ∀r∈rs,State n r.xs r.last → False := by
  induction rs generalizing done_ with
  | nil=>simp
  | cons r rs ih=>
    obtain ⟨pair,rest⟩:=Bool.and_eq_true_iff.mp checks
    obtain ⟨ok,mem⟩:=Bool.and_eq_true_iff.mp pair
    have closed (st:State n r.xs r.last) : False := by
      apply no_state h bad few st ok
      intro p pm sp
      exact earlier _ (List.contains_iff_mem.mp (List.all_eq_true.mp mem p pm)) sp
    have prior : ∀k∈(r.xs,r.last)::done_,State n k.1 k.2 → False := by
      intro k hm
      rcases List.mem_cons.mp hm with eq | old
      · subst k
        exact closed
      · exact earlier k old
    intro s sm
    rcases List.mem_cons.mp sm with eq|old
    · subst s
      exact closed
    · exact ih prior rest s old

end FermatRankBatchCertificate
#print axioms FermatRankBatchCertificate.sound
