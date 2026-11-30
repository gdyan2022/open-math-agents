import FermatExtraIndexRule

/-! A prime divisor of a binary layer cannot feed a forbidden residue-two divisor. -/
namespace FermatMultiplierShiftedWitness
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition FermatFixed8039Phase
open FermatActualExterior FermatOddSources FermatBand7933

def check (d q w:ℕ):Bool:=decide (q≠2 ∧ q≠65537 ∧ q≠y ∧ FermatK4RadixPower.divides q 65536 d=true ∧
    w∣q+1 ∧ w%3=2 ∧ w.Coprime (2*5*65537*y))

theorem excluded {n m d q w:ℕ} (h:Branch n y m) (pr:q.Prime) (cert:check d q w=true):¬d∣m:=by
  obtain ⟨q2,qz,qy,cert,edge,res,cop⟩ : q≠2 ∧ q≠65537 ∧ q≠y ∧ FermatK4RadixPower.divides q 65536 d=true ∧
    w∣q+1 ∧ w%3=2 ∧ w.Coprime (2*5*65537*y):=of_decide_eq_true cert
  intro dm
  have root:q∣shift n 2:=(by simpa only [Nat.add_comm (1:ℕ),pow_mul,show (2:ℕ)^16=65536 by decide]
    using FermatK4RadixPower.divides_sound cert : q∣2^(16*d)+1).trans (layer h dm)
  have mem:=mem_of_mem_erase (member h.perfect (binary h) pr q2 root)
  have expo:=simple h mem q2 qy qz
  have edge':w∣shift n q:=by simpa only [shift,expo,pow_one,Nat.add_comm 1] using edge
  have wn:w∣2*n:=edge'.trans ((total h.perfect) ▸ dvd_prod_of_mem (shift n) mem)
  have two:w.Coprime 2:=cop.coprime_dvd_right (by decide)
  exact minor h res cop (two.dvd_of_dvd_mul_left wn)

private theorem root557 : Nat.Prime 99522059860675884017281:=by
  apply FermatK4Pocklington.node_sound (a:=7) (fs:=[(2,7),(3,1),(131,1),(557,1),(22861,1)])
    (accept:=fun q=>decide (q∈([2,3,131,557,22861]:List ℕ))) ?_ (by decide +kernel)
  intro q _ ok
  have mem:=of_decide_eq_true ok
  change q∈([2,3,131,557,22861]:List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> norm_num1

theorem no557 {n u m:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)):¬557∣m:=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  exact excluded h root557 (w:=116573147) (by decide +kernel)
end FermatMultiplierShiftedWitness
#print axioms FermatMultiplierShiftedWitness.excluded
#print axioms FermatMultiplierShiftedWitness.no557
