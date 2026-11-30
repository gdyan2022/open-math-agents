import FermatNextOrdinaryCandidates
import FermatNextOrdinaryPrefix
import BinarySource8039Complete
import BinaryRank56Context

/-! With an exact initial segment of ordinary primes, any next prime
found from the abundance gap belongs to an explicit finite list. -/
namespace FermatNextOrdinaryState
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatK4CutoffPrimes
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatAdaptiveSeparation (ratio unit)
open FermatResidualActual (weight)
open FermatFixed8039Phase (y)

def fixed : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
def knownSet (xs : List ℕ) := core ∪ xs.toFinset

theorem fixed_core : fixed.toFinset=core := by decide

structure State (n : ℕ) (xs : List ℕ) (last : ℕ) : Prop where
  legal : ∀p∈xs,p∈outside n y
  covered : ∀p∈outside n y,p≤last → p∈xs

def admit (p : ℕ) : Bool :=
  decide (p%3=1) && decide (p.Coprime (Nat.factorialBinarySplitting 997)) &&
    (decide (1000000000000000000<p) || FermatSource8039Window.w.pool.contains p)

def options (lo hi : ℕ) (xs : List ℕ) : List ℕ :=
  FermatNextOrdinaryCandidates.options lo hi y
    (([223,7933,19423]++xs).filter (FermatNextOrdinaryShape.unspent (fixed++xs))) admit

theorem next {n m last J R N d hi:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    {xs:List ℕ} (st:State n xs last) (few:(ordinary n {65537,y}).card≤J)
    (sz:J+3≤R+(knownSet xs).card) (num:(∏p∈knownSet xs,unit p)=ratio N d)
    (heavy:hi<2^128) (gap:ratio N d<2*(1-(R:ℚ)/((hi:ℚ)+1))) :
    ∃p∈options (last+1) hi xs, State n (p::xs) p := by
  let F:=knownSet xs
  have legal : F⊆ordinary n {65537,y}:=union_subset (base h) (fun _ pm=>
    (mem_sdiff.mp (st.legal _ (List.mem_toFinset.mp pm))).1)
  have covered : ∀p∈fixed++xs,p∈F := by
    intro p pm
    rcases List.mem_append.mp pm with coreP|ext
    · exact mem_union_left _ (fixed_core ▸ List.mem_toFinset.mpr coreP)
    · exact mem_union_right _ (List.mem_toFinset.mpr ext)
  obtain ⟨ab,zb,yb⟩:=FermatFixed8039Box.powers h bad
  have unusual : ∀p∈({2,65537,y}:Finset ℕ),hi<weight n p := by
    intro p pm
    simp only [mem_insert,mem_singleton] at pm
    rcases pm with rfl|rfl|rfl
    · exact heavy.trans_le (Nat.pow_le_pow_right (by decide) ab)
    · exact heavy.trans_le ((by decide : 2^128≤65537^16).trans (Nat.pow_le_pow_right (by decide) zb))
    · exact heavy.trans_le ((by decide : 2^128≤y^8).trans (Nat.pow_le_pow_right (by decide) yb))
  obtain ⟨q,oq,off,upper,prior⟩ := FermatNextOrdinaryPrefix.first h F legal subset_union_left few sz num unusual gap
  have offxs : q∉xs:=fun m=>off (mem_union_right _ (List.mem_toFinset.mpr m))
  have lower : last+1≤q:=by by_contra! sm; exact offxs (st.covered _ oq (by omega))
  have prior' (p:ℕ) (lt:p<q) (po:p∈ordinary n {65537,y}) (pc:p∉core) : p∈xs :=
    List.mem_toFinset.mp ((mem_union.mp (prior p po lt)).resolve_left pc)
  obtain ⟨i,a,b,d,ip,form,hit⟩ := FermatNextOrdinaryShape.shape h (by decide) oq upper (fixed++xs) xs
    (fun p pm=>legal (covered p pm)) (fun pm=>off (covered _ pm))
    (fun p pm=>List.mem_append_right _ pm) prior'
  have large : ∀r∈({65537,y}:Finset ℕ),25000≤r := by decide
  obtain ⟨_,gapCore,res⟩ := FermatTwoEven7933.ordinary_data h.perfect h.repeats large h.known h.gap
  have q49 : 49468≤q:=by
    by_contra! small
    exact (mem_sdiff.mp oq).2 (gapCore q (mem_sdiff.mp oq).1 small)
  have qp := (prime (mem_sdiff.mp oq).1).1
  have cop : q.Coprime (Nat.factorialBinarySplitting 997) := by
    rw [←Nat.factorial_eq_factorialBinarySplitting]
    exact qp.coprime_iff_not_dvd.mpr (fun dv=>(by omega : ¬q≤997) (qp.dvd_factorial.mp dv))
  have passes : admit q=true := by
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true (res _ (mem_sdiff.mp oq).1 q49),decide_eq_true cop⟩,?_⟩
    by_cases wide:q≤1000000000000000000
    · exact Bool.or_eq_true_iff.mpr (Or.inr (List.contains_iff_mem.mpr (FermatSource8039Window.complete h q oq wide)))
    · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true (by omega)))
  refine ⟨q,FermatNextOrdinaryCandidates.contains ip (by decide) ⟨lower,upper⟩ passes form hit,?_,?_⟩
  · intro s mem
    rcases List.mem_cons.mp mem with e|sm
    · exact e ▸ oq
    · exact st.legal s sm
  · intro r rm sm
    rcases lt_or_eq_of_le sm with lt|eq
    · exact List.mem_cons_of_mem _ (prior' r lt (mem_sdiff.mp rm).1 (mem_sdiff.mp rm).2)
    · simp [eq]

end FermatNextOrdinaryState
#print axioms FermatNextOrdinaryState.next
