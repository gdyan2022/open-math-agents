import BinaryPrimitiveLayers
import BinaryModularPower

/-! A symbolic product identity for two different prime indices and a modular
test of the quotient. All exponents and the base remain variables throughout
the proofs. Concrete computations use modular exponentiation only. -/
namespace FermatSymbolicCyclotomicPair
open Polynomial

noncomputable def value (b k:ℕ):ℕ:=(eval (b:ℤ) (cyclotomic k ℤ)).natAbs

private theorem expand_value {p k:ℕ} (pr:p.Prime) (nd:¬p∣k) (b:ℕ) :
    value b (k*p)*value b k=value (b^p) k:=by
  have eq:=congrArg (fun f:ℤ[X]=>eval (b:ℤ) f) (cyclotomic_expand_eq_cyclotomic_mul pr nd ℤ)
  change eval _ _ = eval _ _ at eq
  rw [expand_eval,eval_mul] at eq
  simpa only [value,Nat.cast_pow,Int.natAbs_mul] using congrArg Int.natAbs eq.symm

private theorem two (b:ℕ):value b 2=b+1:=by
  unfold value
  rw [cyclotomic_two,eval_add,eval_X,eval_one]
  change Int.natAbs ((b+1:ℕ):ℤ)=b+1
  exact Int.natAbs_natCast _

private theorem single {p:ℕ} (pp:p.Prime) (ns:¬p∣2) (b:ℕ) :
    value b (2*p)*(b+1)=b^p+1:=by simpa only [two] using expand_value pp ns b

theorem balance {b u v:ℕ} (pu:u.Prime) (pv:v.Prime) (nu:¬u∣2) (nv:¬v∣2*u) :
    (b^u+1)*(b^v+1)*value b (2*(u*v))=(b+1)*(b^(u*v)+1):=by
  have x:=single pu nu b
  have y:=single pu nu (b^v)
  have z:=expand_value (k:=2*u) pv nv b
  rw [Nat.mul_assoc] at z
  calc
    _ = (value b (2*u)*(b+1))*(b^v+1)*value b (2*(u*v)):=by rw [x]
    _ = (b+1)*((value b (2*(u*v))*value b (2*u))*(b^v+1)):=by ac_rfl
    _ = (b+1)*((b^v)^u+1):=by rw [z,y]
    _ = _:=by rw [←pow_mul,Nat.mul_comm v u]

theorem lower {b u v H:ℕ} (pu:u.Prime) (up:4 ≤ u) (vp:0 < v) (bp:1<b)
    (bound:H ≤ (b-1)^3) : H < value b (2*(u*v)):=by
  have pos:0<2*(u*v):=by positivity
  have ud:u∣2*(u*v):=(dvd_mul_right u v).trans (dvd_mul_left (u*v) 2)
  have le:=Nat.le_of_dvd (Nat.totient_pos.mpr pos) (Nat.totient_dvd_of_dvd ud)
  rw [Nat.totient_prime pu] at le
  have three:3 ≤ (2*(u*v)).totient:=by omega
  exact bound.trans_lt ((Nat.pow_le_pow_right (by omega : 0<b-1) three).trans_lt
    (sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n:=2*(u*v)) (q:=b) (by have:=pu.two_le; nlinarith) (by omega)))

def cert (r b u v a t:ℕ):Bool:=
  let f:=FermatK4RadixPower.run r b 12
  decide (u<16^12 ∧ v<16^12 ∧ u*v<16^12 ∧
    (t*(f u+1)*(f v+1)*a)%r=1%r ∧ (t*(b+1)*(f (u*v)+1)+1)%r=0)

theorem quotient_test {r b u v a t s:ℕ} (pu:u.Prime) (pv:v.Prime) (nu:¬u∣2) (nv:¬v∣2*u)
    (ok:cert r b u v a t=true) (eq:value b (2*(u*v))=a*s) : r∣s+1:=by
  let f:=FermatK4RadixPower.run r b 12
  obtain ⟨hu,hv,huv,unit,minus⟩ : u<16^12 ∧ v<16^12 ∧ u*v<16^12 ∧
      t*(f u+1)*(f v+1)*a≡1 [MOD r] ∧ (t*(b+1)*(f (u*v)+1)+1)%r=0:=of_decide_eq_true ok
  have run {j:ℕ} (hj:j<16^12) : (f j:ZMod r)=(b:ZMod r)^j:=
    FermatK4RadixPower.correct r b 12 j hj
  have normed:=(ZMod.natCast_eq_natCast_iff _ _ _).mpr unit
  have zero:=(ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero minus)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,run hu,run hv] at normed
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,run huv] at zero
  have id:=balance (b:=b) pu pv nu nv
  rw [eq] at id
  have cast:=congrArg (fun z:ℕ=>(z:ZMod r)) id
  change (((b^u+1)*(b^v+1)*(a*s):ℕ):ZMod r)=_ at cast
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at cast
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add,Nat.cast_one]
  calc
    (s:ZMod r)+1=(t*((b:ZMod r)^u+1)*(b^v+1)*a)*s+1:=by rw [normed,one_mul]
    _=t*((b+1)*((b:ZMod r)^(u*v)+1))+1:=by rw [←cast]; ring
    _=0:=by simpa only [mul_assoc] using zero

end FermatSymbolicCyclotomicPair
#print axioms FermatSymbolicCyclotomicPair.balance
#print axioms FermatSymbolicCyclotomicPair.lower
#print axioms FermatSymbolicCyclotomicPair.quotient_test
