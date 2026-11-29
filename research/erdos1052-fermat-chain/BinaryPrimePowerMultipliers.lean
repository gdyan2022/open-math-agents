import BinarySquarefreeBound

/-! A nonsquarefree binary component in the index-four branch requires
two distinct prime divisors of the multiplier, one dividing the other
minus one. This argument places no bound on the binary exponent. -/
namespace FermatBinaryPrimePowers
open Finset FermatK4MultiplierWindow

theorem two_indices {n y m:ℕ} (h:Branch n y m) (bad:¬Squarefree (2^n.factorization 2+1)) :
    ∃p:ℕ,p.Prime ∧ p∣m ∧ y∣m ∧ p∣y-1 ∧ p<y ∧ 193≤p ∧ p≤531249 := by
  obtain ⟨u,mul,ne,res,div⟩:=FermatBinaryLiftActual.necessary h (fun _=>FermatBinaryLiftTable.window) bad
  have yp:=((h.repeats y).mp (by simp)).1
  have yl:=h.lower
  have yh:=h.upper
  let _ : Fact y.Prime:=⟨yp⟩
  have odd:Odd u:=Nat.not_even_iff_odd.mp (fun e=>h.odd.not_two_dvd_nat (mul ▸ e.two_dvd.mul_left y))
  let x:ZMod y:= -(2:ZMod y)^16
  have xn:x≠0:=by
    have nz:(2:ZMod y)≠0:=(ZMod.natCast_eq_zero_iff 2 y).not.mpr (fun d=>by
      have:=Nat.le_of_dvd (by decide : 0<2) d; omega)
    exact neg_ne_zero.mpr (pow_ne_zero 16 nz)
  have neg:(2:ZMod y)^(16*u) = -1:=by
    have zero:= (ZMod.natCast_eq_zero_iff _ _).mpr div
    push_cast at zero
    exact eq_neg_of_add_eq_zero_left zero
  have xu:x^u=1:=by
    unfold x
    rw [odd.neg_pow,←pow_mul,neg,neg_neg]
  have non:orderOf x≠1:=by
    intro one
    have xe:x=1:=by simpa only [one,pow_one] using pow_orderOf_eq_one x
    have dv:y∣65537:= (ZMod.natCast_eq_zero_iff _ _).mp (by
      change -(2:ZMod y)^16=1 at xe
      have num:((65537:ℕ):ZMod y)=(2:ZMod y)^16+1:=by norm_num
      rw [num]; linear_combination -xe)
    exact ne ((Nat.prime_dvd_prime_iff_eq yp (by norm_num1)).mp dv)
  obtain ⟨p,hp,pd⟩:=Nat.exists_prime_and_dvd non
  have pu:=pd.trans (orderOf_dvd_of_pow_eq_one xu)
  have py:=pd.trans (ZMod.orderOf_dvd_card_sub_one xn)
  have pm:p∣m:=mul ▸ dvd_mul_of_dvd_right pu y
  have ym:y∣m:=mul ▸ dvd_mul_right _ _
  have floor:=FermatK4First193.least_prime h hp pm
  have cop:Nat.Coprime 32 p:=(hp.coprime_iff_not_dvd.mpr (fun d=>by have:=Nat.le_of_dvd (by decide : 0<32) d; omega)).symm
  have top:=Nat.le_of_dvd (show 0<y-1 by omega) (cop.mul_dvd_of_dvd_of_dvd res py)
  exact ⟨p,hp,pm,ym,py,by omega,floor,by omega⟩

theorem prime_power {n y m b e:ℕ} (h:Branch n y m) (bp:b.Prime) (power:m=b^e) :
    Squarefree (2^n.factorization 2+1) := by
  by_contra bad
  obtain ⟨p,pp,pm,ym,_,sep,_⟩:=two_indices h bad
  have yp:=((h.repeats y).mp (by simp)).1
  rw [power] at pm ym
  have ep: p=b :=(Nat.prime_dvd_prime_iff_eq pp bp).mp (pp.dvd_of_dvd_pow pm)
  have ey: y=b :=(Nat.prime_dvd_prime_iff_eq yp bp).mp (yp.dvd_of_dvd_pow ym)
  omega

end FermatBinaryPrimePowers
