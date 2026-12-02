import FermatRankNodeCertificate
import FermatVariablePrefixClip

/-! An exact-prefix certificate with a supplied lower bound on the binary valuation. -/
namespace FermatVariableRankCertificate
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open FermatFixed8039Phase (y)
open EarlierPairArithmetic.FermatActualExterior
open FermatAdaptiveSeparation (ratio unit)
open FermatNextOrdinaryState (State knownSet options)
open FermatRankNodeCertificate (Row Clip Common BranchTest hiAfter covered children)
private theorem cover_mem {xs cs : List ℕ} {lo hi p:ℕ} (good:covered xs lo hi cs=true)
    (mem:p∈FermatOrdinaryCutSuccessor.possible xs lo hi) : p∈cs := by
  obtain ⟨orig,test⟩:=List.mem_filter.mp mem
  have ok:=List.all_eq_true.mp good p orig
  simpa [test] using ok

abbrev CutTest (j a M:ℕ) (r:Row) (c:ℕ) (steps:List ℕ) : Prop :=
  0<c ∧ c≤2^128 ∧ (∀p∈r.xs,p<r.lo) ∧ (∏p∈knownSet r.xs,p)≤r.raw ∧
  a+38+j≤2*M ∧ FermatErasedProductBound.check a c r.count r.den r.raw (ratio r.num r.den) steps=true

def cutOK (j a M:ℕ) (r:Row) (cut:Clip) : Bool :=
  match cut with
  | none=>true
  | some (c,steps)=>decide (CutTest j a M r c steps)

abbrev EndTest (j a M:ℕ) (r:Row) (steps:List ℕ) : Prop :=
  0<r.lo ∧ ((r.lo≤r.last+1 ∧ r.lo≤2^128) ∨ (1<r.lo ∧ 2<ratio r.num r.den*unit (r.lo-1))) ∧
  (∏p∈knownSet r.xs,p)≤r.raw ∧ a+38+j≤2*M ∧
  FermatErasedProductBound.check a r.lo r.count r.den r.raw (ratio r.num r.den) steps=true

def check (j a M:ℕ) (r:Row) : Bool := decide (Common j r) &&
  match r.act with
  | .terminal steps=>decide (EndTest j a M r steps)
  | .branch wide hi cut cs=>decide (BranchTest r wide hi) && cutOK j a M r cut &&
      covered r.xs r.lo (hiAfter hi cut) cs

theorem no_state {j a M n m:ℕ} {r:Row} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (high:M≤n.factorization 2) (few:(ordinary n {65537,y}).card≤j) (st:State n r.xs r.last) (ok:check j a M r=true)
    (next:∀p∈children r,State n (p::r.xs) p → False) : False := by
  obtain ⟨common,action⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨count,den,positive,cross⟩:=of_decide_eq_true common
  have val:=FermatRankPrefixArithmetic.value den positive cross
  cases tag:r.act with
  | terminal steps =>
    rw [tag] at action
    obtain ⟨lo,lb,raw,limit,test⟩:=of_decide_eq_true action
    exact FermatVariableOrdinaryMass.finish h bad M high few st lo lb count den val raw limit steps test
  | branch wide hi cut cs =>
    simp only [tag,Bool.and_eq_true_iff] at action
    obtain ⟨⟨form,clip⟩,coverage⟩:=action
    obtain ⟨cap,hiW,lb,gap⟩:=of_decide_eq_true form
    have successor:∃p∈FermatOrdinaryCutSuccessor.possible r.xs r.lo hi,State n (p::r.xs) p:=by
      cases wide
      · exact FermatOrdinaryCutSuccessor.next (K:=24) h bad st few count val cap (by decide) hiW lb gap
      · exact FermatSecondOrdinaryCut.next (K:=20) h bad st few count val cap (by decide) hiW lb gap
    obtain ⟨p,pm,s⟩:=successor
    apply next p _ s
    simp only [children,tag]
    apply cover_mem coverage
    cases cut with
    | none=>exact pm
    | some pair=>
      obtain ⟨c,steps⟩:=pair
      obtain ⟨pos,bound,prior,raw,limit,test⟩:=of_decide_eq_true (show decide (CutTest j a M r c steps)=true from clip)
      have csize:=FermatVariablePrefixClip.clipped h bad M high few st s pos bound count den val raw limit steps test
      exact FermatOrdinaryCutRestrict.shorter h s prior (by change p≤c-1; omega) pm

abbrev Key := List ℕ × ℕ

def verify (j a M:ℕ) (done_:List Key) : List Row → Bool
  | []=>true
  | r::rs=>check j a M r &&
    (children r).all (fun p=>done_.contains (p::r.xs,p)) &&
    verify j a M ((r.xs,r.last)::done_) rs

theorem sound {n m j a M:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (high:M≤n.factorization 2) (few:(ordinary n {65537,y}).card≤j) {done_:List Key} (rs:List Row)
    (earlier:∀k∈done_,State n k.1 k.2 → False) (checks:verify j a M done_ rs=true) :
    ∀r∈rs,State n r.xs r.last → False := by
  induction rs generalizing done_ with
  | nil=>simp
  | cons r rs ih=>
    obtain ⟨pair,rest⟩:=Bool.and_eq_true_iff.mp checks
    obtain ⟨ok,mem⟩:=Bool.and_eq_true_iff.mp pair
    have closed (st:State n r.xs r.last) : False := by
      apply no_state h bad high few st ok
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

end FermatVariableRankCertificate
#print axioms FermatVariableRankCertificate.sound
