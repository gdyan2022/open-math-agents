import BinaryPartnerFrontier
import FermatWeightedDyadicCharge

/-! Numerical comparisons for the refined dyadic supplier estimate.
At each excluded partner the listed scales include every possible prime
shift. The other shifts have explicit nontrivial factors. -/
namespace FermatWeightedPeriodData
open FermatWeightedDyadic (scales coefficient)
open FermatRemainingPeriods (partner divisor)

abbrev Row := ℕ×List ℕ×List ℕ

def rows : List Row := [
  (549313,[128],[2,3,5,7,41]),
  (5728897,[512],[2,3,5,61,2053]),
  (2246017,[32],[2,3,5,7,37]),
  (1432129,[32,128],[2,3,11,17,349]),
  (16460161,[32],[2,3,7,23,661,5503]),
  (5015233,[128],[2,3,5,13,19]),
  (14747137,[512],[2,3,5,61,239]),
  (12316033,[8],[2,3,5,7,23]),
  (4791937,[512],[2,3,5,13,61]),
  (5227393,[128],[2,3,5,11,47]),
  (10565377,[512],[2,3,5,7,29]),
  (5860993,[8],[2,3,5,11,53]),
  (6734977,[32],[2,3,5,7,61]),
  (4066369,[128,2048],[2,3,11,13,59,607]),
  (13461697,[32],[2,3,5,7,17]),
  (11787649,[8,512,2048],[2,3,17,677,2819]),
  (7182529,[2048],[2,3,7,11,61,137]),
  (7311937,[32],[2,3,5,11,151]),
  (16450177,[2,512],[2,3,5,7]),
  (8259649,[32,128,2048],[2,3,11,73,1171]),
  (8294593,[8],[2,3,5,31,11657]),
  (8394433,[8,128],[2,3,5,97]),
  (8753089,[8],[2,3,7,13,521,1487]),
  (8843713,[8],[2,3,5,7,73]),
  (8875969,[8],[2,3,7,13,29,38237]),
  (9120193,[2048],[2,3,5,23,3167]),
  (10018753,[2048],[2,3,5,11,67]),
  (14477377,[2],[2,3,5,11,14207]),
  (15194689,[8,2048],[2,3,31,137,241,10631]),
  (16268353,[8,2048],[2,3,5,23])]

def pairs : List (ℕ×ℕ) := [
  (1021,4),
  (2789,1),
  (2851,10),
  (3733,2),
  (7529,1),
  (7753,2),
  (8039,1),
  (12323,1),
  (38069,1),
  (56543,1),
  (68659,1),
  (75029,1)]

def cost (y : ℕ) (S : Finset ℕ) : ℚ :=
  2*53/64000000001 + 12/64000000001 +
  2*(65537/65536*1048573/1048572-1-1/65537-1/1048573) + coefficient S*(1/(y:ℚ))

def ineq (y : ℕ) (S : Finset ℕ) : Prop :=
  (34360432957/34359738368:ℚ)*(1-cost y S) <
    10000201301987/10000000000000*((1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2))

instance (y : ℕ) (S : Finset ℕ) : Decidable (ineq y S) := by unfold ineq; infer_instance

def check (row : Row) : Bool :=
  decide (¬ineq row.1 row.2.1.toFinset) &&
    scales.all (fun s=>row.2.1.contains s || row.2.2.any fun d=>
      decide (1<d ∧ d<s*row.1-1 ∧ d∣s*row.1-1))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem checked : ∀row∈rows, check row=true := by decide +kernel

theorem obstruction {row : Row} (mem : row∈rows) :
    (∀s∈scales, (s*row.1-1).Prime → s∈row.2.1.toFinset) ∧ ¬ineq row.1 row.2.1.toFinset := by
  obtain ⟨bound,cover⟩:=Bool.and_eq_true_iff.mp (checked row mem)
  refine ⟨?_,of_decide_eq_true bound⟩
  intro s hs pr
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp cover s hs) with inc|composite
  · exact List.mem_toFinset.mpr (List.contains_iff_mem.mp inc)
  · obtain ⟨d,_,v⟩:=List.any_eq_true.mp composite
    obtain ⟨dl,dh,dv⟩:=of_decide_eq_true v
    rcases (Nat.dvd_prime pr).mp dv with one|all <;> omega

theorem cover : ∀v∈FermatPeriodFrontier.pairs,
    rows.any (fun row=>row.1==partner v) || pairs.contains v = true := by decide +kernel

theorem size : pairs.length=12 := by decide +kernel

theorem subset : ∀v∈pairs, v∈FermatPeriodFrontier.pairs := by decide +kernel

theorem bounds : ∀v∈pairs, 12809531344 ≤ 16*divisor v ∧ 16*divisor v ≤ 17293366984016 := by decide +kernel

end FermatWeightedPeriodData
