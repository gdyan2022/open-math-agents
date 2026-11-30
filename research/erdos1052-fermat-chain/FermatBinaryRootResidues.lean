import FermatSymbolicOddLayers
import BinaryModularPower

/-! Congruences for two binary cyclotomic factors, using modular powers
after cancelling the known ramified part of the integer denominator. -/
namespace FermatBinaryRootResidues
open Finset Polynomial FermatSymbolicCyclotomicPair

private theorem one {b:ℕ}:value b 2=b+1:=by
  unfold value
  rw [cyclotomic_two,eval_add,eval_X,eval_one]
  exact Int.natAbs_natCast _

theorem shape_single {b p:ℕ} (bp:1<b) (pp:p.Prime) (po:Odd p) :
    (b+1)*value b (2*p)=b^p+1:=by
  have prod:=FermatSymbolicOddLayers.product bp po
  rw [pp.divisors,prod_pair pp.ne_one.symm,Nat.mul_one,one] at prod
  exact prod

private theorem cancel {D N V a M c k:ℕ} (shape:D*V=N) (an:a≠0) (co:M.Coprime k)
    (den:D≡a*k [MOD a*M]) (num:N≡a*(k*c) [MOD a*M]) : V≡c [MOD M]:=by
  have congr: a*(k*V)≡a*(k*c) [MOD a*M]:=by
    rw [←Nat.mul_assoc]
    exact (den.symm.mul_right V).trans (shape ▸ num)
  exact Nat.ModEq.cancel_left_of_coprime co.gcd_eq_one (Nat.ModEq.mul_left_cancel' an congr)

private def run (r b e:ℕ):ℕ:=FermatK4RadixPower.run r b 12 e

private theorem modpow {r b e:ℕ} (bound:e<16^12) : b^e≡run r b e [MOD r]:=by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_pow,run,FermatK4RadixPower.correct r b 12 e bound]

def singleTest (b v a M k c:ℕ):Bool:=decide (a≠0 ∧ M.Coprime k ∧ v<16^12 ∧
    b+1≡a*k [MOD a*M] ∧ run (a*M) b v+1≡a*(k*c) [MOD a*M])

def mixedTest (b u v a M k c:ℕ):Bool:=
  let f:=run (a*M) b
  decide (a≠0 ∧ M.Coprime k ∧ u<16^12 ∧ v<16^12 ∧ u*v<16^12 ∧
    (f u+1)*(f v+1)≡a*k [MOD a*M] ∧ (b+1)*(f (u*v)+1)≡a*(k*c) [MOD a*M])

theorem single {b v a M k c:ℕ} (bp:1<b) (vp:v.Prime) (vo:Odd v)
    (test:singleTest b v a M k c=true) : value b (2*v)≡c [MOD M]:=by
  obtain ⟨nz,co,exp,den,num⟩:a≠0 ∧ M.Coprime k ∧ v<16^12 ∧
    b+1≡a*k [MOD a*M] ∧ run (a*M) b v+1≡a*(k*c) [MOD a*M]:=of_decide_eq_true test
  exact cancel (shape_single bp vp vo) nz co den (((modpow exp).add_right 1).trans num)

theorem mixed {b u v a M k c:ℕ} (pu:u.Prime) (pv:v.Prime) (nu:¬u∣2) (nv:¬v∣2*u)
    (test:mixedTest b u v a M k c=true) : value b (2*(u*v))≡c [MOD M]:=by
  let f:=run (a*M) b
  obtain ⟨nz,co,eu,ev,uv,den,num⟩:a≠0 ∧ M.Coprime k ∧ u<16^12 ∧ v<16^12 ∧ u*v<16^12 ∧
    (f u+1)*(f v+1)≡a*k [MOD a*M] ∧ (b+1)*(f (u*v)+1)≡a*(k*c) [MOD a*M]:=of_decide_eq_true test
  exact cancel (balance pu pv nu nv) nz co
    ((((modpow eu).add_right 1).mul ((modpow ev).add_right 1)).trans den)
    ((((modpow uv).add_right 1).mul_left (b+1)).trans num)

end FermatBinaryRootResidues
#print axioms FermatBinaryRootResidues.single
#print axioms FermatBinaryRootResidues.mixed
