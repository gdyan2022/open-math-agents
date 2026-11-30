import Mathlib

/-! The five small moduli in the independently checked dyadic cover of
the 65537 row. Twelve squarings suffice after phase 13. No concrete
ordinary power at a large exponent is evaluated. -/
namespace FermatFixed8039LayerResidues

def residues (r b:ℕ):ℕ→ℕ
  | 0 => b%r
  | j+1 => (residues r b j)^2%r

theorem correct (r b j:ℕ) : (residues r b j:ZMod r)=(b:ZMod r)^(2^j):=by
  induction j with
  | zero => simp [residues]
  | succ j ih => rw [residues,ZMod.natCast_mod,Nat.cast_pow,ih,pow_succ 2 j,pow_mul]

def targets:Finset ℕ:={7,19,61,631,2521}
private def trigger:Fin 12→ℕ:=![631,7,19,7,2521,7,61,7,19,7,61,7]

private theorem checked : ∀j:Fin 12,let r:=trigger j
    r∈targets ∧ residues r 65537 25=residues r 65537 13 ∧ (residues r 65537 (13+j.val)+3)%r=0:=by
  decide +kernel

private theorem offset {r b l k:ℕ} (eq:residues r b l=residues r b k) (i:ℕ) :
    residues r b (l+i)=residues r b (k+i):=by
  induction i with
  | zero => simpa only [Nat.add_zero] using eq
  | succ i ih => exact congrArg (fun t:ℕ=>t^2%r) ih

private theorem repeat_cycle {r:ℕ} (eq:residues r 65537 25=residues r 65537 13) (t:ℕ) :
    residues r 65537 (13+12*t)=residues r 65537 13:=by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (offset ih 12).trans eq

theorem cover {k:ℕ} (lk:13 ≤ k) : ∃r∈targets,r∣65537^(2^k)+3:=by
  let j:Fin 12:=⟨(k-13)%12,Nat.mod_lt _ (by decide)⟩
  let r:=trigger j
  obtain ⟨rm,period,hit⟩:=checked j
  refine ⟨r,rm,?_⟩
  have eq:k=(13+12*((k-13)/12))+j.val:=by dsimp only [j]; omega
  have same:residues r 65537 k=residues r 65537 (13+j.val):=
    (congrArg (residues r 65537) eq).trans (offset (repeat_cycle period ((k-13)/12)) j.val)
  have dv:r∣residues r 65537 k+3:=by rw [same]; exact Nat.dvd_of_mod_eq_zero hit
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have cast:=(ZMod.natCast_eq_zero_iff _ _).mpr dv
  simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,correct] using cast

end FermatFixed8039LayerResidues
#print axioms FermatFixed8039LayerResidues.cover
