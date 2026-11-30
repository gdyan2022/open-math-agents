import FermatPrimitiveSourceWindow
import FermatFixed8039BinaryBlocks

/-! Two different prescribed signed orders have distant ordinary divisors. -/
namespace FermatFixedPrimitiveWindows
open FermatK4MultiplierWindow FermatBinaryPartition FermatFixed8039Phase FermatSymbolicMixedRoots
open FermatFixed8039BinaryBlocks (indices)
private theorem totient_product {p q:ℕ} (pp:p.Prime) (qp:q.Prime) (neq:p≠q)
    (po:Odd p) (qo:Odd q):(2*(p*q)).totient=(p-1)*(q-1):=by
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr (po.mul qo)),Nat.totient_mul ((Nat.coprime_primes pp qp).mpr neq),
    Nat.totient_two,Nat.totient_prime pp,Nat.totient_prime qp,one_mul]

set_option maxRecDepth 16000 in
set_option exponentiation.threshold 6000 in
theorem mixed {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)):
    ∃p∈ranked n y (8039*y),10^1577<p:=by
  have yp:=((h.repeats y).mp (by simp)).1
  have form: (2*(8039*y)).totient=(8039-1)*(y-1):=totient_product (by norm_num1) yp (by decide)
    (by decide) (by decide)
  have sz:FermatSmoothParityCount.count 5239 328 255≤37854379:=by
    rw [FermatSmoothCountArithmetic.count_eq]; decide +kernel
  have frac:=FermatPrefixSourceDivisors.fraction (W:=10^1577) h (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sz
  apply FermatPrimitiveSourceWindow.primitive (C:=35) h (indices h bad) (by decide) (by decide) _ frac
  rw [form]; decide +kernel

set_option maxRecDepth 16000 in
theorem partner {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)):
    ∃p∈ranked n y y,10^162<p:=by
  have yp:=((h.repeats y).mp (by simp)).1
  have form:(2*y).totient=y-1:=by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr (by decide : Odd y)),Nat.totient_two,Nat.totient_prime yp,one_mul]
  have sz:FermatSmoothParityCount.count 539 34 27≤45221:=by
    rw [FermatSmoothCountArithmetic.count_eq]; decide +kernel
  have frac:=FermatPrefixSourceDivisors.fraction (W:=10^162) h (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sz
  apply FermatPrimitiveSourceWindow.primitive (C:=22) h ((dvd_mul_left y 8039).trans (indices h bad)) (by decide) (by decide) _ frac
  rw [form]; decide +kernel
end FermatFixedPrimitiveWindows
#print axioms FermatFixedPrimitiveWindows.mixed
#print axioms FermatFixedPrimitiveWindows.partner
