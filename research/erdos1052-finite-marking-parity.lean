import OMAReductions.ResSquare29

/-!
# Parity in the eighteen-stage estimate

This refines the exponent-764 bound of `SquareIndex`, retaining its hypotheses
and the contributions credited in that source. For odd exponents the local
estimate has one extra unit of slack. If the total multiplicity were 29,
equality in the global bound would force every exponent to be even.
-/

namespace ParityStageBound
open FixedThreeForest FiniteEight Finset

private theorem stage_parity {p e : ℕ} (off : ¬3 ∣ p) :
    2 * e + e % 2 ≤ 3 * stages p e + 1 := by
  have count := count_le (e := e) off
  rw [lower_count] at count
  have parity := Nat.mod_mod_of_dvd e (by decide : 2 ∣ 6)
  split_ifs at count <;> omega

theorem total {m : ℕ} (off : ¬3 ∣ m) (four : m.primeFactors.card ≤ 4)
    (cap : (∑ p ∈ m.primeFactors, stages p (m.factorization p)) ≤ 18) :
    m.primeFactorsList.length ≤ 28 := by
  let K := m.primeFactors
  let v := m.factorization
  have price (p : ℕ) (hp : p ∈ K) : 2 * v p + v p % 2 ≤ 3 * stages p (v p) + 1 :=
    stage_parity (fun d => off (d.trans (Nat.dvd_of_mem_primeFactors hp)))
  have sum := sum_le_sum price
  simp only [sum_add_distrib, ←mul_sum, sum_const, smul_eq_mul, mul_one] at sum
  have split : (∑ p ∈ K, v p) =
      2 * (∑ p ∈ K, v p / 2) + ∑ p ∈ K, v p % 2 := by
    rw [mul_sum, ←sum_add_distrib]
    exact sum_congr rfl (fun p _ => by omega)
  have len : m.primeFactorsList.length = ∑ p ∈ K, v p := by
    rw [←ArithmeticFunction.cardFactors_apply, ArithmeticFunction.cardFactors_eq_sum_factorization]
    rfl
  change K.card ≤ 4 at four
  change (∑ p ∈ K, stages p (v p)) ≤ 18 at cap
  omega

theorem all_limits {W} (h : Rules W) {m : ℕ} (hm : Odd m)
    (th : W 3 (256^m+1) + W 3 (3^764+1) ≤ 764)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p (256^m+1) + W p (3^764+1) ≤ 1) :
    m.primeFactorsList.length ≤ 28 ∧ m.primeFactors.card ≤ 4 ∧
      ∀ p ∈ m.primeFactors, m.factorization p ≤ 27 ∧ (p%3=1 → m.factorization p ≤ 18) := by
  obtain ⟨off, cap⟩ := DistinctStageInventory.stages18 hm h th simple
  have four := SquareIndex.distinct_four h hm th simple
  exact ⟨total off four cap, four, (DistinctStageInventory.size off cap).2.2⟩

theorem unitary_limits {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only3 : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=3) (hm : Odd m)
    (ha : padicValNat 2 n = 8*m) (he : n.factorization 3 = 764) :
    m.primeFactorsList.length ≤ 28 ∧ m.primeFactors.card ≤ 4 ∧
      ∀ p ∈ m.primeFactors, m.factorization p ≤ 27 ∧ (p%3=1 → m.factorization p ≤ 18) := by
  obtain ⟨W,h,th,simple⟩ := unitary_model hn only3 hm ha (by rw [he])
  rw [he] at th simple
  exact all_limits h hm th simple

theorem marking_limits {T : (ℕ→ℕ)→ℕ→ℕ→ℕ→ℕ}
    (rules : ∀ g b c, T g b c 2=b ∧ T g b c 3=c ∧
      (∀ x y : ℕ, x≠0 → y≠0 → T g b c (x*y)=T g b c x+T g b c y) ∧
      (∀ p : ℕ, p.Prime → 3<p → T g b c p=g p+T g b c (p+1)))
    {m : ℕ} (hm : Odd m)
    (fits : ∀ (g : ℕ→ℕ) (B c : ℕ), (∀ p, B<p → g p=0) →
      T g 0 c ((256^m+1)*(1+3^764)) ≤ 764*c + ∑ p ∈ Finset.range (B+1), g p) :
    m.primeFactorsList.length ≤ 28 ∧ m.primeFactors.card ≤ 4 ∧
      ∀ p ∈ m.primeFactors, m.factorization p ≤ 27 ∧ (p%3=1 → m.factorization p ≤ 18) := by
  obtain ⟨W,h,th,simple⟩ := marking_model rules hm (by decide : 764%8=4) fits
  exact all_limits h hm th simple

end ParityStageBound
#print axioms ParityStageBound.total
#print axioms ParityStageBound.unitary_limits
#print axioms ParityStageBound.marking_limits
