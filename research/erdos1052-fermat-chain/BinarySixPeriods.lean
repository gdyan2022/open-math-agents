import BinaryTwelvePeriods
import FermatDyadicPredecessorActual
import BinarySharpDyadicTail

/-! The actual list of smooth prime factors bounds the non-dyadic
tail by 7/1000. Testing proper factors of possible predecessors
then rules out six of the twelve partner periods. -/
namespace FermatSixPeriods
open FermatK4MultiplierWindow FermatBinaryPartition FermatGlobalPartnerPeriod
open FermatRemainingPeriods (partner divisor)
open FermatDyadicPredecessor (budget names FarFamily necessary_with)
open FermatWeightedDyadic (scales)

theorem far {y : ℕ} (yp : y.Prime) (yl : 40423 ≤ y) : FarFamily y (names y) (7/1000) := by
  intro A sub ap _ _ T res odd hit allowed missing
  exact FermatSharpDyadic.without T A yp (by omega) ap res odd hit allowed
    (FermatSharpDyadic.product yl sub) missing

abbrev Row := ℕ×List (ℕ×ℕ)×List ℕ
def rows : List Row := [
  (535489,[(32,14)],[2,3,5,7,13,19,61,317,607]),
  (2977153,[(8,116)],[2,3,5,7,11,13,19,41,67,131,163,181,311,1523,6121,8369]),
  (7309249,[(2,44),(32,80),(128,32)],[2,3,5,7,11,13,17,19,31,37,47,61,101,103,137,191,709,769,977,1109,14717]),
  (10856257,[(2,26)],[2,3,5,17,19,101,431,499]),
  (13182529,[(2,2),(32,104),(512,20)],[2,3,5,7,11,13,17,19,43,89,293,353,433,587,3259]),
  (14405569,[(2,20),(8,170)],[2,3,5,7,11,13,17,23,31,41,43,53,97,167,179,227,599,673,769,809,1171,4019,22153,26417,61519,104851])]
def pairs : List (ℕ×ℕ) := [(1021,4),(2851,10),(3733,2),(7529,1),(8039,1),(12323,1)]
def selected (row : Row) : Finset ℕ := (row.2.1.map Prod.fst).toFinset
def threshold (row : Row) (s : ℕ) := (row.2.1.lookup s).getD 2
def hasFactor (row : Row) (n : ℕ) := row.2.2.any fun d=>decide (1<d ∧ d<n ∧ d∣n)

private theorem composite {row : Row} {n : ℕ} (test : hasFactor row n=true) : ¬n.Prime := by
  intro pr
  obtain ⟨d,_,f⟩:=List.any_eq_true.mp test
  obtain ⟨dl,dh,div⟩:=of_decide_eq_true f
  rcases (Nat.dvd_prime pr).mp div with one|all <;> omega

def pass (r : Row) : Bool :=
  decide (FermatWeightedDyadic.floorValue r.1 ≤
    (34360432957/34359738368:ℚ)*(1-budget r.1 (selected r) (threshold r) (7/1000))) &&
  scales.all (fun s=>decide (s∈selected r) || hasFactor r (s*r.1-1)) &&
  decide (∀s∈selected r, 2 ≤ threshold r s ∧
    (List.range (threshold r s)).all (fun k=>decide (k%6≠2) || hasFactor r (k*(s*r.1-1)-1))=true)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
private theorem checks : ∀r∈rows, pass r=true := by decide +kernel

theorem impossible {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n))
    {r : Row} (mem : r∈rows) (same : r.1=y) : False := by
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp (checks r mem)
  obtain ⟨bound,allowed⟩:=Bool.and_eq_true_iff.mp a
  have floor := of_decide_eq_true bound
  have tests := of_decide_eq_true b
  have cover : ∀s∈scales,(s*r.1-1).Prime → s∈selected r := by
    intro s hs pr
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp allowed s hs) with inc|f
    · exact of_decide_eq_true inc
    · exact False.elim (composite f pr)
  have pred : ∀s∈selected r,∀k : ℕ,k%6=2 → k<threshold r s → ¬(k*(s*r.1-1)-1).Prime := by
    intro s hs k res lt
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (tests s hs).2 k (List.mem_range.mpr lt)) with ne|f
    · exact False.elim (of_decide_eq_true ne res)
    · exact composite f
  have ne : y≠65537 := by
    obtain ⟨_,_,v,_⟩:=FermatBinaryLiftActual.necessary h (fun _=>FermatBinaryLiftTable.window) bad
    exact v
  have yl := h.lower
  have yp := ((h.repeats y).mp (by simp)).1
  have lo := FermatPeriodFrontier.exponent_lower h bad
  rw [same] at floor cover pred
  exact (not_lt_of_ge floor) (necessary_with h ne (by omega) _ _ cover pred (fun _ hs=>(tests _ hs).1) (far yp yl))

theorem cover : ∀v∈FermatWeightedPeriodData.pairs,
    (rows.any (fun r=>r.1==partner v) || pairs.contains v)=true := by decide +kernel
theorem subset : ∀v∈pairs, v∈FermatWeightedPeriodData.pairs := by decide +kernel
theorem size : pairs.length=6 := by decide +kernel

theorem finite {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    ∃k : ℕ, (period y,k)∈pairs ∧ y=partner (period y,k) ∧ divisor (period y,k)∣m := by
  obtain ⟨k,mem,ident,div,_⟩:=FermatTwelveBinaryPeriods.finite h bad
  refine ⟨k,?_,ident,div⟩
  rcases Bool.or_eq_true_iff.mp (cover _ mem) with gone|present
  · obtain ⟨r,hr,eq⟩:=List.any_eq_true.mp gone
    exact False.elim (impossible h bad hr ((beq_iff_eq.mp eq).trans ident.symm))
  · exact List.contains_iff_mem.mp present

theorem criterion {n y m : ℕ} (h : Branch n y m) :
    (∃v∈pairs, divisor v∣m) ↔ ¬Squarefree (seed n) := by
  constructor
  · rintro ⟨v,hv,dm⟩
    exact (FermatTwelveBinaryPeriods.criterion h).mp ⟨v,subset v hv,dm⟩
  · intro bad
    obtain ⟨k,mem,_,div⟩:=finite h bad
    exact ⟨_,mem,div⟩

end FermatSixPeriods
