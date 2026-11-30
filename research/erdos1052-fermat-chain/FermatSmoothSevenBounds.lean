import FermatSmoothSevenGrid
import FermatPeriodDivisorFamily

/-! Numerical endpoints of the seven-sieved smooth grid. -/
namespace FermatSmoothSevenBounds
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatSymbolicMixedRoots
open FermatFixed8039Phase (y)
open FermatFixed8039BinaryBlocks (indices)

private def fold (f:ℕ→ℕ):ℕ→ℕ→ℕ
  | 0,acc=>acc
  | n+1,acc=>fold f n (acc+f n)
private theorem fold_eq (f:ℕ→ℕ) (n acc:ℕ):fold f n acc=acc+∑a∈range n,f a:=by
  induction n generalizing acc with
  | zero=>simp [fold]
  | succ n ih=>rw [fold,ih,sum_range_succ]; omega
private def evaluate (L J K:ℕ):ℕ:=
  2+5*fold (fun j=>fold (FermatSmoothSevenGrid.height L j) ((K+1)/2) 0) J 0
private theorem calc_grid (L J K:ℕ):FermatSmoothSevenGrid.count L J K=evaluate L J K:=by
  simp only [FermatSmoothSevenGrid.count,evaluate,fold_eq,zero_add]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem partner_cap:FermatSmoothSevenGrid.count 555 35 27≤43607:=by rw [calc_grid]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem mixed_cap:FermatSmoothSevenGrid.count 5475 343 267≤36222732:=by rw [calc_grid]; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
set_option exponentiation.threshold 6000 in
theorem mixed {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)):
    ∃p∈ranked n y (8039*y),10^1648<p:=by
  have yp:=((h.repeats y).mp (by simp)).1
  have pu:(8039:ℕ).Prime:=by norm_num1
  have form:(2*(8039*y)).totient=8038*(y-1):=by
    rw [Nat.totient_mul (by decide : (2:ℕ).Coprime (8039*y)),Nat.totient_mul (by decide +kernel : (8039:ℕ).Coprime y),
      Nat.totient_two,Nat.totient_prime pu,Nat.totient_prime yp,one_mul]
  have cap:=mixed_cap
  have frac:=FermatSmoothSevenGrid.fraction (W:=10^1648) h (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cap
  apply FermatPrimitiveSourceWindow.primitive (C:=35) h (indices h bad) (by decide) (by decide) _ frac
  rw [form]; decide +kernel

set_option maxRecDepth 8000 in
theorem partner {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)):
    ∃p∈ranked n y y,10^167<p:=by
  have yp:=((h.repeats y).mp (by simp)).1
  have form:(2*y).totient=y-1:=by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr (by decide : Odd y)),Nat.totient_two,Nat.totient_prime yp,one_mul]
  have cap:=partner_cap
  have frac:=FermatSmoothSevenGrid.fraction (W:=10^167) h (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cap
  apply FermatPrimitiveSourceWindow.primitive (C:=22) h ((dvd_mul_left y 8039).trans (indices h bad)) (by decide) (by decide) _ frac
  rw [form]; decide +kernel
end FermatSmoothSevenBounds
#print axioms FermatSmoothSevenBounds.mixed
#print axioms FermatSmoothSevenBounds.partner
