import BinaryOrderDivisibility

/-! A finite collection of arithmetic witnesses can prove that whole
divisibility classes of exponent multipliers are impossible. -/
namespace FermatPeriodIndexTools
open FermatK4MultiplierWindow

abbrev Nodes := List FermatOrderWitnessPrimes.Node
def eligible (nodes : Nodes) (p : ℕ) := p==2 || nodes.any fun x=>x.1==p
def good (nodes : Nodes) (x : FermatOrderWitnessPrimes.Node) :=
  FermatK4Pocklington.node (eligible nodes) x.1 x.2.1 x.2.2

theorem prime {nodes : Nodes} (all : ∀x∈nodes, good nodes x=true)
    {p : ℕ} (hp : eligible nodes p=true) : p.Prime := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases Bool.or_eq_true_iff.mp hp with two|other
    · obtain rfl : p=2 := beq_iff_eq.mp two
      exact Nat.prime_two
    · obtain ⟨x,hx,eq⟩:=List.any_eq_true.mp other
      obtain rfl : x.1=p := beq_iff_eq.mp eq
      exact FermatK4Pocklington.node_sound (fun q hq hgood=>ih q hq hgood) (all x hx)

abbrev IndexWitness := ℕ×ℕ×ℕ
def valid (nodes : Nodes) (w : IndexWitness) : Bool :=
  let d:=w.1
  let q:=w.2.1
  let r:=w.2.2
  FermatK4RadixPower.divides q 2 (16*d) &&
    (if r=0 then decide (q%3=2 ∧ ¬65537∣q)
     else eligible nodes q && eligible nodes r &&
       decide (17000000 ≤ q ∧ r≠2 ∧ r<40423 ∧ r∉FermatBand7933.core ∧ r∣q+1))

theorem impossible {n y m : ℕ} (h : Branch n y m) {nodes : Nodes}
    (cert : ∀x∈nodes, good nodes x=true) {w : IndexWitness}
    (checked : valid nodes w=true) : ¬w.1∣m := by
  unfold valid at checked
  dsimp only at checked
  obtain ⟨mod,rest⟩:=Bool.and_eq_true_iff.mp checked
  have root : w.2.1∣2^(16*w.1)+1 := by
    simpa only [add_comm (1:ℕ)] using FermatK4RadixPower.divides_sound mod
  split at rest
  · obtain ⟨res,off⟩:=of_decide_eq_true rest
    exact FermatBinaryCongruences.exclude_index h root res off
  · obtain ⟨known,checks⟩:=Bool.and_eq_true_iff.mp rest
    obtain ⟨qp,rp⟩:=Bool.and_eq_true_iff.mp known
    obtain ⟨large,r2,rl,miss,div⟩:=of_decide_eq_true checks
    exact FermatK4MultiplierWindow.shifted h (prime cert qp) large root (prime cert rp) r2 rl miss div

end FermatPeriodIndexTools
