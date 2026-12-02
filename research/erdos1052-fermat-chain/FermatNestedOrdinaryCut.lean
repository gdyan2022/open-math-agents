import FermatNestedOrdinaryReserve
import FermatNestedReserveGap
import FermatOrdinaryCutSuccessor

/-! The same ordinary candidates can be used up to the 128-bit endpoint. -/
namespace FermatNestedOrdinaryCut
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatK4CutoffPrimes
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatAdaptiveSeparation (ratio unit)
open FermatResidualActual (weight)
open FermatFixed8039Phase (y)
open FermatNextOrdinaryState (fixed knownSet fixed_core State options admit)
open FermatProtectedOrdinaryReserve (unusual weight_of_ordinary)
open FermatSecondOrdinaryReserve (special_heavy)
open FermatNestedOrdinaryReserve (reserve used)
open FermatWindowRankByPrefix (far)
open FermatOrdinaryCutSuccessor (possible)

def need₃ (xs:List ℕ):ℕ:=20-used xs (10^60)
def need₂ (xs:List ℕ):ℕ:=max (24-used xs (10^30)) (need₃ xs)
def need₁ (xs:List ℕ):ℕ:=max (29-used xs (10^18)) (need₂ xs)

def cost (xs:List ℕ) (R hi:ℕ):ℚ:=
  FermatNestedReserveGap.cost R hi (10^18) (10^30) (10^60) (need₁ xs) (need₂ xs) (need₃ xs)

theorem next {n m last J R N d hi lo:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    {xs:List ℕ} (st:State n xs last) (few:(ordinary n {65537,y}).card≤J)
    (sz:J+3≤R+(knownSet xs).card) (num:(∏p∈knownSet xs,unit p)=ratio N d)
    (short:hi<(2^128:ℕ))
    (lb:lo≤last+1 ∨ (1<lo ∧ 2<ratio N d*unit (lo-1)))
    (gap:ratio N d<2*(1-cost xs R hi)) :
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
  have ord18:26≤(far n y (10^18)).card:=by
    change 26≤(far n y 1000000000000000000).card
    have large:=FermatMultiplierWindowAmplification.at18 h bad
    omega
  have a:=FermatNestedOrdinaryReserve.count h bad st (by decide : (10:ℕ)^18≤10^60) ord18
  have b:=FermatNestedOrdinaryReserve.count h bad st (by decide : (10:ℕ)^30≤10^60) (FermatDistantOrdinaryPrimes.at30 h bad)
  have c:=FermatNestedOrdinaryReserve.count h bad st (le_refl ((10:ℕ)^60)) (FermatDistantOrdinaryPrimes.at60 h bad)
  let A:=reserve n xs (10^18)
  let B:=reserve n xs (10^30)
  let C:=reserve n xs (10^60)
  have au:A⊆U:=fun _ hp=>(mem_filter.mp hp).1
  have ba:B⊆A:=FermatNestedOrdinaryReserve.antitone (by decide)
  have cb:C⊆B:=FermatNestedOrdinaryReserve.antitone (by decide)
  have ck:need₃ xs≤C.card:=by unfold need₃; change 20-used xs (10^60)≤(reserve n xs (10^60)).card; omega
  have bk:need₂ xs≤B.card:=by
    apply max_le _ (ck.trans (card_le_card cb))
    change 24-used xs (10^30)≤(reserve n xs (10^30)).card
    omega
  have ak:need₁ xs≤A.card:=by
    apply max_le _ (bk.trans (card_le_card ba))
    change 29-used xs (10^18)≤(reserve n xs (10^18)).card
    omega
  obtain ⟨t,tm,tu⟩:=FermatNestedReserveGap.first au ba cb cnt ak bk ck
    (by decide : (10:ℕ)^18≤10^30) (by decide : (10:ℕ)^30≤10^60)
    (fun _ hp=>(mem_filter.mp hp).2) (fun _ hp=>(mem_filter.mp hp).2) (fun _ hp=>(mem_filter.mp hp).2) perf gap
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
  have test:=FermatOrdinaryModTest.necessary qp (by omega) (upper.trans short.le)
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

end FermatNestedOrdinaryCut
#print axioms FermatNestedOrdinaryCut.next
