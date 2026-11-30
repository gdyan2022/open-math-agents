import FermatSymbolicCyclotomicPair

/-! For an odd index t, the factors Φ_(2d)(x), d dividing t, multiply
to x^t+1. No evaluation in this module has a concrete base or index. -/
namespace FermatSymbolicOddLayers
open Finset Polynomial FermatSymbolicCyclotomicPair

private theorem indices {t:ℕ} (ho:Odd t) :
    (2*t).divisors\t.divisors = t.divisors.image (fun d=>2*d):=by
  ext i
  constructor
  · intro mem
    obtain ⟨mi,no⟩:=mem_sdiff.mp mem
    have dv:=Nat.dvd_of_mem_divisors mi
    have even:2∣i:=by
      by_contra odd
      have cp:=Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp (fun h=>odd h.two_dvd))
      exact no (Nat.mem_divisors.mpr ⟨cp.dvd_of_dvd_mul_left dv,ho.pos.ne'⟩)
    obtain ⟨d,eq⟩:=even
    rw [eq] at dv
    exact mem_image.mpr ⟨d,Nat.mem_divisors.mpr
      ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) dv,ho.pos.ne'⟩,eq.symm⟩
  · intro mem
    obtain ⟨d,md,rfl⟩:=mem_image.mp mem
    have dt:=Nat.dvd_of_mem_divisors md
    exact mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 dt,Nat.mul_ne_zero (by decide) ho.pos.ne'⟩,
      fun aff=>ho.not_two_dvd_nat ((dvd_mul_right 2 d).trans (Nat.dvd_of_mem_divisors aff))⟩

theorem cast_value {x:ℕ} (hx:1≤x) (d:ℕ) :
    (value x d:ℤ)=eval (x:ℤ) (cyclotomic d ℤ):=by
  unfold value
  rw [Int.natCast_natAbs,abs_of_nonneg (cyclotomic_nonneg d (by exact_mod_cast hx))]

theorem product {x t:ℕ} (hx:1<x) (odd:Odd t) :
    (∏d∈t.divisors,value x (2*d)) = x^t+1:=by
  have eq:=congrArg (eval (x:ℤ))
    (X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
      (dvd_mul_left t 2) (Nat.mul_ne_zero (by decide : 2≠0) odd.pos.ne'))
  change eval _ _=eval _ _ at eq
  rw [indices odd,Finset.prod_image (fun _ _ _ _ h=>Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h)] at eq
  simp only [eval_mul,eval_sub,eval_X_pow,eval_one,eval_prod] at eq
  have big:1<(x:ℤ)^t:=one_lt_pow₀ (by exact_mod_cast hx) odd.pos.ne'
  have cancel: (x:ℤ)^t-1 ≠ 0:=by omega
  have fact: ((x:ℤ)^t-1)*((x:ℤ)^t+1)=(x:ℤ)^(2*t)-1:=by
    rw [mul_comm 2 t,pow_mul]; ring
  have got:=mul_left_cancel₀ cancel (eq.trans fact.symm)
  apply (Nat.cast_injective (R:=ℤ))
  push_cast
  simpa only [cast_value hx.le] using got

private theorem not_power {d:ℕ} (odd:Odd d) (big:1<d) {p:ℕ} (pp:p.Prime) (k:ℕ) :
    p^k≠2*d:=by
  intro eq
  obtain ⟨r,rp,rd⟩:=Nat.exists_prime_and_dvd big.ne'
  have a:2∣p:=Nat.prime_two.dvd_of_dvd_pow (eq ▸ dvd_mul_right 2 d)
  have b:r∣p:=rp.dvd_of_dvd_pow (eq ▸ rd.trans (dvd_mul_left d 2))
  have e2:=Nat.prime_dvd_prime_iff_eq Nat.prime_two pp |>.mp a
  have er:=Nat.prime_dvd_prime_iff_eq rp pp |>.mp b
  exact odd.not_two_dvd_nat ((er.trans e2.symm) ▸ rd)

private theorem reduce {x r d:ℕ} (pos:1≤x) :
    (value x d:ZMod r)=eval (x:ZMod r) (cyclotomic d (ZMod r)):=by
  have e:=congrArg (Int.castRingHom (ZMod r)) (cast_value pos d)
  have map:=eval_natCast_map (Int.castRingHom (ZMod r)) (cyclotomic d ℤ) x
  simpa only [Int.coe_castRingHom,Int.cast_natCast,map_cyclotomic] using e.trans map.symm

theorem residue_one {x r d:ℕ} (pos:1≤x) (odd:Odd d) (big:1<d) (hx:x≡1 [MOD r]) :
    value x (2*d)≡1 [MOD r]:=by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have eq:=(ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
  rw [reduce pos,eq,Nat.cast_one,eval_one_cyclotomic_not_prime_pow (fun pp k=>not_power odd big pp k)]

theorem residue_zero {x r d:ℕ} (pos:1≤x) (big:1<d) (hx:r∣x) :
    value x (2*d)≡1 [MOD r]:=by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [reduce pos,(ZMod.natCast_eq_zero_iff _ _).mpr hx,Nat.cast_one,←coeff_zero_eq_eval_zero,
    cyclotomic_coeff_zero _ (by omega)]

end FermatSymbolicOddLayers
#print axioms FermatSymbolicOddLayers.product
#print axioms FermatSymbolicOddLayers.residue_one
#print axioms FermatSymbolicOddLayers.residue_zero
