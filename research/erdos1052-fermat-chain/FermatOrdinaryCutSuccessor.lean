import FermatOrdinaryModTest
import FermatProtectedOrdinaryReserve
import FermatWeightedNextGap

/-! Ordinary successors of a prefix when 24 components stay beyond
the decimal cutoff. Each finite successor also satisfies both modular
Fermat tests. -/
namespace FermatOrdinaryCutSuccessor
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatK4CutoffPrimes
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatAdaptiveSeparation (ratio unit)
open FermatResidualActual (weight)
open FermatFixed8039Phase (y)
open FermatNextOrdinaryState (fixed knownSet fixed_core State options admit)
open FermatProtectedOrdinaryReserve (data special_heavy protectedSet unusual weight_of_ordinary)

def possible (xs:List ℕ) (lo hi:ℕ) : List ℕ :=
  (options lo hi xs).filter FermatOrdinaryModTest.passes

theorem next {n m last J R N d hi lo K:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    {xs:List ℕ} (st:State n xs last) (few:(ordinary n {65537,y}).card≤J)
    (sz:J+3≤R+(knownSet xs).card) (num:(∏p∈knownSet xs,unit p)=ratio N d)
    (bounded:∀p∈xs,p≤10^30) (budget:K≤24) (short:hi<10^30)
    (lb:lo≤last+1 ∨ (1<lo ∧ 2<ratio N d*unit (lo-1)))
    (gap:ratio N d<2*(1-(((R-K:ℕ):ℚ)/((hi:ℚ)+1)+(K:ℚ)/((10^30:ℕ)+1)))) :
    ∃p∈possible xs lo hi, State n (p::xs) p := by
  let F:=knownSet xs
  have legal : F⊆ordinary n {65537,y}:=union_subset (base h) (fun _ pm=>
    (mem_sdiff.mp (st.legal _ (List.mem_toFinset.mp pm))).1)
  have covered : ∀p∈fixed++xs,p∈F := by
    intro p pm
    rcases List.mem_append.mp pm with coreP|ext
    · exact mem_union_left _ (fixed_core ▸ List.mem_toFinset.mpr coreP)
    · exact mem_union_right _ (List.mem_toFinset.mpr ext)
  let U:=n.primeFactors\F
  obtain ⟨two,cnt,pos,perf⟩:=FermatPrefixComponent.prepare h F legal few sz num
  obtain ⟨prot,pcard,heavy⟩:=data h bad st bounded
  obtain ⟨t,tm,tu⟩:=FermatWeightedNextGap.first cnt prot (budget.trans pcard) heavy perf gap
  obtain ⟨q,qm,minimal⟩:=exists_min_image U (weight n) ⟨t,tm⟩
  have qu:weight n q≤hi:=(minimal t tm).trans tu
  obtain ⟨qn,off⟩:=mem_sdiff.mp qm
  have notSpecial:q∉unusual:=fun hs=>(not_lt_of_ge qu) (short.trans (special_heavy h bad q hs))
  have b:q≠2:=fun v=>notSpecial (v ▸ (by decide))
  have z:q≠65537:=fun v=>notSpecial (v ▸ (by decide))
  have partner:q≠y:=fun v=>notSpecial (v ▸ (by decide))
  have ord:q∈ordinary n {65537,y}:=mem_filter.mpr ⟨mem_erase.mpr ⟨b,qn⟩,by simp [z,partner]⟩
  have oq:q∈outside n y:=mem_sdiff.mpr ⟨ord,fun c=>off (mem_union_left _ c)⟩
  have weightQ:=weight_of_ordinary h ord
  have upper:q≤hi:=weightQ ▸ qu
  have prior (p:ℕ) (po:p∈ordinary n {65537,y}) (small:p<q) : p∈F := by
    by_contra missing
    have pq:=minimal p (mem_sdiff.mpr ⟨mem_of_mem_erase (mem_filter.mp po).1,missing⟩)
    rw [weightQ,weight_of_ordinary h po] at pq
    omega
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
  have low:lo≤q:=by
    rcases lb with fromLast|⟨lp,ab⟩
    · exact fromLast.trans lower
    · have wt:=FermatRankMassLookahead.abundance_floor pos perf lp ab q qm
      rwa [weightQ] at wt
  have test:=FermatOrdinaryModTest.necessary qp (by omega) (upper.trans (short.le.trans (by decide)))
  refine ⟨q,List.mem_filter.mpr ⟨FermatNextOrdinaryCandidates.contains ip (by decide)
    ⟨low,upper⟩ passes form hit,test⟩,?_,?_⟩
  · intro s mem
    rcases List.mem_cons.mp mem with e|sm
    · exact e ▸ oq
    · exact st.legal s sm
  · intro r rm sm
    rcases lt_or_eq_of_le sm with lt|eq
    · exact List.mem_cons_of_mem _ (prior' r lt (mem_sdiff.mp rm).1 (mem_sdiff.mp rm).2)
    · simp [eq]

end FermatOrdinaryCutSuccessor
#print axioms FermatOrdinaryCutSuccessor.next
