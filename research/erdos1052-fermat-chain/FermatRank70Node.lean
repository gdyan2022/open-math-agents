import FermatIntegerWindowGap
import FermatRankFamilyTable

/-! Arithmetic and successor witnesses for the three-window ordinary-prime count. -/
namespace FermatRank70Node
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open FermatFixed8039Phase (y)
open EarlierPairArithmetic.FermatActualExterior
open FermatAdaptiveSeparation (ratio unit)
open FermatNextOrdinaryState (State knownSet)
open FermatRankNodeCertificate (Row Clip Common hiAfter children covered)
open FermatRankFamilyTable (Table cover)
open FermatRankBatchCertificate (Key)

abbrev Ac := 397059458144

abbrev Above (r:Row) := 1<r.lo ∧ 2*r.den*(r.lo-1)<r.num*r.lo

abbrev ClipTest (r:Row) (c:ℕ) (steps:List ℕ) : Prop :=
  0<c ∧ c≤2^128 ∧ (∀p∈r.xs,p<r.lo) ∧ (∏p∈knownSet r.xs,p)≤r.raw ∧
  FermatIntegerErasedTrace.check Ac c r.count r.den r.raw r.num r.den steps=true

def cutOK (r:Row) : Clip → Bool
  | none=>true
  | some (c,steps)=>decide (ClipTest r c steps)

abbrev BranchTest (r:Row) (hi:ℕ) : Prop :=
  hi<2^128 ∧ (r.lo≤r.last+1 ∨ Above r) ∧ FermatIntegerWindowGap.gap r.xs r.count hi r.num r.den=true

abbrev EndTest (r:Row) (steps:List ℕ) : Prop :=
  0<r.lo ∧ ((r.lo≤r.last+1 ∧ r.lo≤2^128) ∨ Above r) ∧
  (∏p∈knownSet r.xs,p)≤r.raw ∧
  FermatIntegerErasedTrace.check Ac r.lo r.count r.den r.raw r.num r.den steps=true

def check (t:Table) (r:Row) : Bool := decide (Common 68 r) &&
  match r.act with
  | .terminal steps=>decide (EndTest r steps)
  | .branch _ hi cut cs=>decide (BranchTest r hi) && cutOK r cut && cover t r.xs r.lo (hiAfter hi cut) cs

private theorem cover_mem {xs cs : List ℕ} {lo hi p:ℕ} (good:covered xs lo hi cs=true)
    (mem:p∈FermatOrdinaryCutSuccessor.possible xs lo hi) : p∈cs := by
  obtain ⟨orig,test⟩:=List.mem_filter.mp mem
  have ok:=List.all_eq_true.mp good p orig
  simpa [test] using ok

private theorem above {r:Row} (den:0<r.den) (a:Above r) :
    1<r.lo ∧ 2<ratio r.num r.den*unit (r.lo-1) :=
  ⟨a.1,FermatIntegerWindowGap.floor_correct den a.1 a.2⟩

theorem no_state {n m:ℕ} {r:Row} {t:Table} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (few:(ordinary n {65537,y}).card≤68) (st:State n r.xs r.last) (valid:t.valid=true)
    (ok:check t r=true) (next:∀p∈children r,State n (p::r.xs) p → False) : False := by
  obtain ⟨common,action⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨count,den,positive,cross⟩:=of_decide_eq_true common
  have val:=FermatRankPrefixArithmetic.value den positive cross
  have limit:Ac+38+68≤2*198529729136:=by decide
  cases tag:r.act with
  | terminal steps=>
    rw [tag] at action
    obtain ⟨lo,lb,raw,test⟩:=of_decide_eq_true action
    exact FermatErasedOrdinaryMass.finish h bad few st lo (lb.imp_right (above den)) count den val raw limit steps
      (FermatIntegerErasedTrace.correct den lo steps test)
  | branch f hi cut cs=>
    simp only [tag,Bool.and_eq_true_iff] at action
    obtain ⟨⟨form,clip⟩,coverage⟩:=action
    obtain ⟨short,lb,gap⟩:=of_decide_eq_true form
    obtain ⟨p,pm,s⟩:=FermatNestedOrdinaryCut.next h bad st few count val short (lb.imp_right (above den))
      (FermatIntegerWindowGap.gap_correct den gap)
    apply next p _ s
    simp only [children,tag]
    apply cover_mem (FermatRankFamilyTable.covered_of_table valid coverage)
    cases cut with
    | none=>exact pm
    | some pair=>
      obtain ⟨c,steps⟩:=pair
      obtain ⟨pos,bound,prior,raw,test⟩:=of_decide_eq_true (show decide (ClipTest r c steps)=true from clip)
      have smaller:=FermatErasedPrefixClip.clipped h bad few st s pos bound count den val raw limit steps
        (FermatIntegerErasedTrace.correct den pos steps test)
      exact FermatOrdinaryCutRestrict.shorter h s prior (by change p≤c-1; omega) pm

def verify (t:Table) (done_:List Key) : List Row → Bool
  | []=>true
  | r::rs=>check t r && (children r).all (fun p=>done_.contains (p::r.xs,p)) &&
      verify t ((r.xs,r.last)::done_) rs

theorem sound {n m:ℕ} {t:Table} (valid:t.valid=true) (h:Branch n y m) (bad:¬Squarefree (seed n))
    (few:(ordinary n {65537,y}).card≤68) {done_:List Key} (rs:List Row)
    (earlier:∀k∈done_,State n k.1 k.2 → False) (checks:verify t done_ rs=true) :
    ∀r∈rs,State n r.xs r.last → False := by
  induction rs generalizing done_ with
  | nil=>simp
  | cons r rs ih=>
    obtain ⟨pair,rest⟩:=Bool.and_eq_true_iff.mp checks
    obtain ⟨ok,mem⟩:=Bool.and_eq_true_iff.mp pair
    have closed (st:State n r.xs r.last) : False := by
      apply no_state h bad few st valid ok
      intro p pm sp
      exact earlier _ (List.contains_iff_mem.mp (List.all_eq_true.mp mem p pm)) sp
    have prior : ∀k∈(r.xs,r.last)::done_,State n k.1 k.2 → False := by
      intro k hm
      rcases List.mem_cons.mp hm with eq|old
      · subst k
        exact closed
      · exact earlier k old
    intro s sm
    rcases List.mem_cons.mp sm with eq|old
    · subst s
      exact closed
    · exact ih prior rest s old

end FermatRank70Node
#print axioms FermatRank70Node.sound
