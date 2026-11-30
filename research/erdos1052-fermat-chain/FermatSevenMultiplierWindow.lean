import FermatSmoothSevenBounds

/-! The seven-sieved cutoffs persist under quadrupling the decimal
exponent for each extra prime factor of the multiplier. -/
namespace FermatSevenMultiplierWindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatSymbolicMixedRoots
open FermatFixed8039Phase (y)
open FermatSmoothSevenGrid (height count)
open FermatSmoothWindowScaling (blocks)

theorem quadruple (L J K:ℕ):count (4*L) (4*J) (4*K)≤64*count L J K:=by
  have cell (j r b s:ℕ) (hr:r<4) (hs:s<4):
      height (4*L) (4*j+r) (4*b+s)≤4*height L j b:=by unfold height; omega
  let M:=(K+1)/2
  have rangeinc:range ((4*K+1)/2)⊆range (4*M):=by
    apply range_mono
    dsimp only [M]; omega
  have row (j r:ℕ) (hr:r<4):
      (∑b∈range ((4*K+1)/2),height (4*L) (4*j+r) b)≤16*∑b∈range M,height L j b:=by
    have a:=sum_le_sum_of_subset_of_nonneg rangeinc (fun b _ _ => Nat.zero_le (height (4*L) (4*j+r) b))
    have x:=blocks M (height (4*L) (4*j+r)) (fun b=>4*height L j b) (cell j r · · hr)
    rw [←mul_sum] at x
    omega
  have x:=blocks J (fun j=>∑b∈range ((4*K+1)/2),height (4*L) j b) (fun j=>16*∑b∈range M,height L j b) row
  rw [←mul_sum] at x
  change 2+5*(∑j∈range (4*J),∑b∈range ((4*K+1)/2),height (4*L) j b)≤64*(2+5*(∑j∈range J,∑b∈range M,height L j b))
  omega

theorem scale (L J K k:ℕ):count (4^k*L) (4^k*J) (4^k*K)≤64^k*count L J K:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    have q:=quadruple (4^k*L) (4^k*J) (4^k*K)
    simp only [pow_succ' 4,pow_succ' 64,Nat.mul_assoc]
    exact q.trans (Nat.mul_le_mul_left 64 ih)

set_option maxRecDepth 16000 in
set_option exponentiation.threshold 6000 in
theorem mixed {n m s:ℕ} (h:Branch n y m) (sp:0<s) (part:12408108071*s∣m)
    (rough:∀p∈s.primeFactorsList,p.Prime ∧ 331≤p):
    ∃p∈ranked n y (12408108071*s),10^(1648*4^s.primeFactorsList.length)<p:=by
  have yp:=((h.repeats y).mp (by simp)).1
  have pu:(8039:ℕ).Prime:=by norm_num1
  have form:(2*12408108071).totient=8038*(y-1):=by
    change (2*(8039*y)).totient=_
    rw [Nat.totient_mul (by decide : (2:ℕ).Coprime (8039*y)),Nat.totient_mul (by decide +kernel : (8039:ℕ).Coprime y),
      Nat.totient_two,Nat.totient_prime pu,Nat.totient_prime yp,one_mul]
  have ok:FermatPrimitiveSourceWindow.eligible (12408108071*s):=Or.inl (by change 1543489<2*(12408108071*s); omega)
  apply FermatPrimitiveMultiplierGrowth.scaled_by (L:=5475) (J:=343) (K:=267) (N:=36222732) (C₀:=35)
    h sp part rough (by decide) ok (by decide) (by decide) _ count (scale _ _ _)
    (fun w z v a c=>FermatSmoothSevenGrid.fraction h w z v a c)
    FermatSmoothSevenBounds.mixed_cap (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [form]; decide +kernel

set_option maxRecDepth 8000 in
theorem partner {n m s:ℕ} (h:Branch n y m) (sp:0<s) (part:y*s∣m)
    (rough:∀p∈s.primeFactorsList,p.Prime ∧ 331≤p):
    ∃p∈ranked n y (y*s),10^(167*4^s.primeFactorsList.length)<p:=by
  have yp:=((h.repeats y).mp (by simp)).1
  have form:(2*y).totient=y-1:=by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr (by decide : Odd y)),Nat.totient_two,Nat.totient_prime yp,one_mul]
  have ok:FermatPrimitiveSourceWindow.eligible (y*s):=Or.inl (by change 1543489<2*(1543489*s); omega)
  apply FermatPrimitiveMultiplierGrowth.scaled_by (L:=555) (J:=35) (K:=27) (N:=43607) (C₀:=22)
    h sp part rough (by decide) ok (by decide) (by decide) _ count (scale _ _ _)
    (fun w z v a c=>FermatSmoothSevenGrid.fraction h w z v a c)
    FermatSmoothSevenBounds.partner_cap (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [form]; decide +kernel

end FermatSevenMultiplierWindow
#print axioms FermatSevenMultiplierWindow.scale
#print axioms FermatSevenMultiplierWindow.mixed
#print axioms FermatSevenMultiplierWindow.partner
