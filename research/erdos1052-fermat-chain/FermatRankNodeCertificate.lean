import FermatRankPrefixArithmetic
import FermatSecondOrdinaryCut
import FermatOrdinaryCutRestrict
import FermatErasedPrefixClip

/-! One certificate describes a terminal product bound or a finite successor
interval. The coverage check can skip the primality tests for a listed
successor, whose individual contradiction is supplied by the next node. -/
namespace FermatRankNodeCertificate
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open FermatFixed8039Phase (y)
open EarlierPairArithmetic.FermatActualExterior
open FermatAdaptiveSeparation (ratio unit)
open FermatNextOrdinaryState (State knownSet options)

abbrev Clip := Option (ℕ × List ℕ)
inductive Action where
  | terminal (steps : List ℕ)
  | branch (wide : Bool) (hi : ℕ) (cut : Clip) (children : List ℕ)
deriving Repr

structure Row where
  xs : List ℕ
  last : ℕ
  count : ℕ
  num : ℕ
  den : ℕ
  raw : ℕ
  lo : ℕ
  act : Action

def covered (xs : List ℕ) (lo hi : ℕ) (cs : List ℕ) : Bool :=
  (options lo hi xs).all fun p=>cs.contains p || !FermatOrdinaryModTest.passes p

private theorem covered_mem {xs cs : List ℕ} {lo hi p:ℕ} (good:covered xs lo hi cs=true)
    (mem:p∈FermatOrdinaryCutSuccessor.possible xs lo hi) : p∈cs := by
  obtain ⟨orig,test⟩:=List.mem_filter.mp mem
  have ok:=List.all_eq_true.mp good p orig
  simpa [test] using ok

abbrev Common (j:ℕ) (r:Row) : Prop :=
  j+3≤r.count+(knownSet r.xs).card ∧ 0<r.den ∧
  0<(∏p∈knownSet r.xs,p) ∧
  (∏p∈knownSet r.xs,p)*r.num=(∏p∈knownSet r.xs,(p+1))*r.den

abbrev CutTest (j a:ℕ) (r:Row) (c:ℕ) (steps:List ℕ) : Prop :=
  0<c ∧ c≤2^128 ∧ (∀p∈r.xs,p<r.lo) ∧ (∏p∈knownSet r.xs,p)≤r.raw ∧
  a+38+j≤2*198529729136 ∧ FermatErasedProductBound.check a c r.count r.den r.raw (ratio r.num r.den) steps=true

def cutOK (j a:ℕ) (r:Row) (cut:Clip) : Bool :=
  match cut with
  | none=>true
  | some (c,steps)=>decide (CutTest j a r c steps)

def hiAfter (hi:ℕ) : Clip → ℕ
  | none=>hi
  | some (c,_)=>c-1

def window (wide:Bool) : ℕ := if wide then 2^128 else 10^30
def reserve (wide:Bool) : ℕ := if wide then 20 else 24

abbrev BranchTest (r:Row) (wide:Bool) (hi:ℕ) : Prop :=
  (∀p∈r.xs,p≤window wide) ∧ hi<window wide ∧
  (r.lo≤r.last+1 ∨ (1<r.lo ∧ 2<ratio r.num r.den*unit (r.lo-1))) ∧
  ratio r.num r.den<2*(1-(((r.count-reserve wide:ℕ):ℚ)/((hi:ℚ)+1)+
    (reserve wide:ℚ)/((window wide:ℚ)+1)))

abbrev EndTest (j a:ℕ) (r:Row) (steps:List ℕ) : Prop :=
  0<r.lo ∧ ((r.lo≤r.last+1 ∧ r.lo≤2^128) ∨ (1<r.lo ∧ 2<ratio r.num r.den*unit (r.lo-1))) ∧
  (∏p∈knownSet r.xs,p)≤r.raw ∧ a+38+j≤2*198529729136 ∧
  FermatErasedProductBound.check a r.lo r.count r.den r.raw (ratio r.num r.den) steps=true

def check (j a:ℕ) (r:Row) : Bool := decide (Common j r) &&
  match r.act with
  | .terminal steps=>decide (EndTest j a r steps)
  | .branch wide hi cut cs=>decide (BranchTest r wide hi) && cutOK j a r cut &&
      covered r.xs r.lo (hiAfter hi cut) cs

def children (r:Row) : List ℕ :=
  match r.act with
  | .terminal _=>[]
  | .branch _ _ _ cs=>cs

theorem no_state {j a n m:ℕ} {r:Row} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (few:(ordinary n {65537,y}).card≤j) (st:State n r.xs r.last) (ok:check j a r=true)
    (next:∀p∈children r,State n (p::r.xs) p → False) : False := by
  obtain ⟨common,action⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨count,den,positive,cross⟩:=of_decide_eq_true common
  have val:=FermatRankPrefixArithmetic.value den positive cross
  cases tag:r.act with
  | terminal steps =>
    rw [tag] at action
    obtain ⟨lo,lb,raw,limit,test⟩:=of_decide_eq_true action
    exact FermatErasedOrdinaryMass.finish h bad few st lo lb count den val raw limit steps test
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
    apply covered_mem coverage
    cases cut with
    | none=>exact pm
    | some pair=>
      obtain ⟨c,steps⟩:=pair
      obtain ⟨pos,bound,prior,raw,limit,test⟩:=of_decide_eq_true (show decide (CutTest j a r c steps)=true from clip)
      have csize:=FermatErasedPrefixClip.clipped h bad few st s pos bound count den val raw limit steps test
      exact FermatOrdinaryCutRestrict.shorter h s prior (by change p≤c-1; omega) pm

end FermatRankNodeCertificate
#print axioms FermatRankNodeCertificate.no_state
