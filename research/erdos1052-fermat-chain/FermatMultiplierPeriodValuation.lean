import FermatExtraIndexRule

/-! In the remaining nonsquarefree branch the signed period occurs exactly once in the multiplier. -/
namespace FermatMultiplierPeriodValuation
open FermatK4MultiplierWindow FermatBinaryPartition FermatExtraIndexRule
set_option maxRecDepth 24000
theorem once {n y m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    m.factorization 8039=1:=by
  obtain ⟨rfl,_,dm⟩:=FermatLastBinaryPeriod.data h bad
  have prime:(8039:ℕ).Prime:=by norm_num1
  have low:=prime.factorization_pos_of_dvd h.odd.pos.ne' ((by decide : (8039:ℕ)∣12408108071).trans dm)
  have miss:¬8039^2∣m:=denied h (d:=8039^2) (w:=16544133377) (by decide +kernel)
  have high : ¬ (2 ≤ m.factorization 8039) := fun ge=>miss ((prime.pow_dvd_iff_le_factorization h.odd.pos.ne').mpr ge)
  omega
end FermatMultiplierPeriodValuation
#print axioms FermatMultiplierPeriodValuation.once
