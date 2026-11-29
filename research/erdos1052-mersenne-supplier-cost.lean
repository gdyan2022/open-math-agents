import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Analysis.Complex.ExponentialBounds

/-! @CBaquero's merged PR #43411 uses the primality of exponents
and Chebyshev's estimate for this project. Its SeedBudget.logarithmic proves
y² log y ≤ 16(a+1) for the excess binary-source count y, via estimates on
all Mersenne leaves. @Carson1903 previously obtained a quadratic budget by
spacing odd exponents (78b93da65a). Here the argument is applied directly
to an arbitrary family of Mersenne divisors of a fixed integer Y, yielding
a bound for all children of a shared supplier. A cutoff at m log(m)/3 also gives
m² log m ≤ 6(a+1) for any family of simple Mersenne primes. The exact
unitary-product identity is from @adammcarter's PR #1834. -/

open Finset Filter Real
namespace OMA.MersennePrimeCost

/-- A finite family of distinct primes with m elements has total cost at least
m² log m/6, once m exceeds an absolute threshold. -/
theorem large_prime_sum : ∃ N : ℕ, ∀ S : Finset ℕ, (∀ p∈S, p.Prime) → N≤S.card →
    (S.card : ℝ)^2*Real.log S.card ≤ 6 * (∑ p∈S,p : ℕ) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1/10))
  obtain ⟨N,hN⟩ := exists_nat_ge (max A (Real.exp 3))
  refine ⟨N, ?_⟩
  intro S primes card
  let m : ℝ := S.card
  let x := m*Real.log m/3
  have mn : (N:ℝ)≤ m := by dsimp [m]; exact_mod_cast card
  have ma : A≤ m := (le_max_left _ _).trans (hN.trans mn)
  have me : Real.exp 3≤ m := (le_max_right _ _).trans (hN.trans mn)
  have mp : 0< m := (Real.exp_pos _).trans_le me
  have ml : 3≤Real.log m := (Real.le_log_iff_exp_le mp).mpr me
  have mx : m≤x := by dsimp [x]; nlinarith [mul_le_mul_of_nonneg_left ml mp.le]
  have xl : Real.log m≤Real.log x := Real.log_le_log mp mx
  have xp : 0<Real.log x := by linarith
  have base := hA x (ma.trans mx)
  have const : Real.log 4+1/10≤3/2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have cap : (Nat.primeCounting ⌊x⌋₊ : ℝ)≤ m/2 := by
    refine base.trans ((div_le_iff₀ xp).mpr ?_)
    have cx := mul_le_mul_of_nonneg_right const (mp.le.trans mx)
    have mlx := mul_le_mul_of_nonneg_left xl mp.le
    dsimp only [x] at cx ⊢
    linarith
  let lo := S.filter (fun p : ℕ => (p:ℝ)≤x)
  let hi := S.filter (fun p : ℕ => ¬ (p:ℝ)≤x)
  have lowSub : lo ⊆ Nat.primesLE ⌊x⌋₊ := by
    intro p hp
    obtain ⟨hs,hx⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hx,primes p hs⟩
  have hc := card_le_card lowSub
  rw [Nat.primesLE_card_eq_primeCounting] at hc
  have lc : (lo.card:ℝ)≤ m/2 := (by exact_mod_cast hc : (lo.card:ℝ)≤Nat.primeCounting ⌊x⌋₊).trans cap
  have part : (lo.card:ℝ)+hi.card=m := by
    dsimp only [lo,hi,m]
    exact_mod_cast card_filter_add_card_filter_not (s:=S) (fun p : ℕ => (p:ℝ)≤x)
  have hbig : m/2≤(hi.card:ℝ) := by linarith
  have cost : (hi.card:ℝ)*x ≤ ∑ p∈S,(p:ℝ) := by
    calc
      _ = ∑ p∈hi,x := by simp
      _ ≤ ∑ p∈hi,(p:ℝ) := sum_le_sum fun _ hp => le_of_lt (lt_of_not_ge (mem_filter.mp hp).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have main := (mul_le_mul_of_nonneg_right hbig (mp.le.trans mx)).trans cost
  dsimp only [x] at main
  change m^2 * Real.log m ≤ _
  push_cast
  nlinarith only [main]

theorem mersenne_exponents {T : Finset ℕ} (primes : ∀p∈T,p.Prime)
    (head : ∀p∈T, ∃j : ℕ, p+1=2^j) : ∃ k : ℕ → ℕ,
    (∀p∈T, p+1=2^(k p)) ∧ Set.InjOn k (T : Set ℕ) ∧ (∀j∈T.image k, j.Prime) := by
  classical
  choose! k val using head
  have inj : Set.InjOn k (T : Set ℕ) := by
    intro p hp q hq eq
    have a := val p hp
    have b := val q hq
    rw [eq] at a
    omega
  refine ⟨k,val,inj,?_⟩
  intro j hj
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
  apply Nat.Prime.of_mersenne
  have eq : mersenne (k p) = p := by
    unfold mersenne
    have := val p hp
    omega
  rw [eq]
  exact primes p hp

theorem prime_exponents_budget {n : ℕ} {T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sub : T ⊆ n.primeFactors) (simple : ∀ p∈T, n.factorization p=1)
    (head : ∀p∈T, ∃j : ℕ, p+1=2^j) : ∃ J : Finset ℕ,
    J.card=T.card ∧ (∀j∈J, j.Prime) ∧ ∑j∈J,j ≤ n.factorization 2+1 := by
  classical
  obtain ⟨k,val,inj,prime⟩ := mersenne_exponents (fun _ hp => Nat.prime_of_mem_primeFactors (sub hp)) head
  refine ⟨T.image k,card_image_of_injOn inj,prime,?_⟩
  have pd : 2^(∑p∈T,k p) ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn,← prod_pow_eq_pow_sum]
    refine (prod_dvd_prod_of_dvd (s:=T) (fun p => 2^(k p)) (fun p => 1+p^n.factorization p) ?_).trans
      (prod_dvd_prod_of_subset T n.primeFactors _ sub)
    intro p hp
    rw [← val p hp, simple p hp,pow_one,add_comm]
  have cost := (Nat.prime_two.pow_dvd_iff_le_factorization (by have := hn.2; omega : 2*n≠0)).mp pd
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply, Nat.prime_two.factorization_self] at cost
  rw [sum_image (fun x hx y hy eq => inj hx hy eq)]
  omega
/-- A finite, computable test for the Mersenne factors of one supplier.
For each cutoff X>0, at most π(X) exponents lie below the cutoff; each
remaining Mersenne factor costs at least X bits in Y. -/
theorem common_supplier_threshold {Y : ℕ} {T : Finset ℕ} (y : 0<Y)
    (primes : ∀p∈T,p.Prime) (head : ∀p∈T, ∃j : ℕ, p+1=2^j)
    (divides : ∀p∈T,p∣Y) {X : ℕ} (xp : 0<X) :
    T.card ≤ Nat.primeCounting X + Nat.log 2 Y / X := by
  classical
  obtain ⟨k,val,inj,prim⟩ := mersenne_exponents primes head
  let lo := T.filter (fun p => k p≤X)
  let hi := T.filter (fun p => ¬k p≤X)
  have hiT : hi⊆T := filter_subset _ _
  have small : lo.card≤Nat.primeCounting X := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    refine card_le_card_of_injOn k ?_ (fun p hp q hq eq => inj (mem_filter.mp hp).1 (mem_filter.mp hq).1 eq)
    intro p hp
    obtain ⟨ht,hx⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hx,prim _ (mem_image_of_mem _ ht)⟩
  have hincl : hi⊆Y.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨primes p (hiT hp),divides p (hiT hp),y.ne'⟩
  have pd := (prod_dvd_prod_of_subset hi Y.primeFactors id hincl).trans (Nat.prod_primeFactors_dvd Y)
  have supply : 2^(X*hi.card)≤Y := by
    calc
      _ = ∏_p∈hi,2^X := by simp [pow_mul]
      _ ≤ ∏p∈hi,p := prod_le_prod' fun p hp => by
        have hx : X+1≤k p := by have := (mem_filter.mp hp).2; omega
        have h := Nat.pow_le_pow_right (by decide : 0<2) hx
        rw [pow_succ,← val p (hiT hp)] at h
        have pos : 0<2^X := by positivity
        omega
      _ ≤ Y := Nat.le_of_dvd y pd
  have cost := Nat.le_log_of_pow_le (by decide : 1<2) supply
  have big : hi.card≤Nat.log 2 Y/X := (Nat.le_div_iff_mul_le xp).mpr ((Nat.mul_comm _ _).trans_le cost)
  have partition : lo.card+hi.card=T.card := card_filter_add_card_filter_not (s:=T) _
  omega

/-- If all heads divide a single positive integer Y, their count also forces
log Y to grow at least as fast as m² log m. This allows shared suppliers. -/
theorem common_supplier_log_budget : ∃ N : ℕ, ∀ {Y : ℕ} {T : Finset ℕ},
    0<Y → (∀p∈T,p.Prime) → (∀p∈T, ∃j : ℕ, p+1=2^j) → (∀p∈T,p∣Y) → N≤T.card →
    (T.card:ℝ)^2 * Real.log T.card * Real.log 2 ≤ 7*Real.log Y := by
  obtain ⟨N,hN⟩ := large_prime_sum
  obtain ⟨Q,hQ⟩ := exists_nat_ge (Real.exp 42)
  refine ⟨max N Q,?_⟩
  intro Y T y primes head divides big
  obtain ⟨k,val,inj,prim⟩ := mersenne_exponents primes head
  have hs : (T.image k).card=T.card := card_image_of_injOn inj
  have cost := hN (T.image k) prim (hs ▸ ((le_max_left _ _).trans big))
  rw [hs,sum_image (fun a ha b hb eq => inj ha hb eq)] at cost
  have incl : T⊆Y.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨primes p hp,divides p hp,y.ne'⟩
  have dp : (∏p∈T,p) ∣ Y := (prod_dvd_prod_of_subset T Y.primeFactors id incl).trans (Nat.prod_primeFactors_dvd Y)
  have prodLE : 2^(∑p∈T,k p) ≤ 2^T.card * Y := by
    calc
      _ = ∏p∈T,(p+1) := by
        rw [← prod_pow_eq_pow_sum]
        exact prod_congr rfl fun p hp => (val p hp).symm
      _ ≤ ∏p∈T,(2*p) := prod_le_prod' fun p hp => by have := (primes p hp).two_le; omega
      _ = 2^T.card * ∏p∈T,p := by rw [prod_mul_distrib]; simp
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd y dp)
  have realLE : (2:ℝ)^(∑p∈T,k p) ≤ 2^T.card*(Y:ℝ) := by exact_mod_cast prodLE
  have logs := Real.log_le_log (by positivity) realLE
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at logs
  have combine := mul_le_mul_of_nonneg_right cost (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  have expLE : Real.exp 42≤T.card := hQ.trans (by exact_mod_cast (le_max_right _ _).trans big)
  have cardP : 0<(T.card:ℝ) := (Real.exp_pos _).trans_le expLE
  have ln := (Real.le_log_iff_exp_le cardP).mpr expLE
  have cn : 0<T.card := by exact_mod_cast cardP
  have card1 : (1:ℝ)≤T.card := by exact_mod_cast cn
  have xcard : (42:ℝ)≤T.card*Real.log T.card := by
    nlinarith [mul_nonneg (sub_nonneg.mpr card1) (show 0≤Real.log T.card by linarith)]
  have step := mul_le_mul_of_nonneg_right xcard
    (mul_nonneg cardP.le (Real.log_nonneg (by norm_num : (1:ℝ)≤2)))
  nlinarith only [logs,combine,step]

/-- Specializing the common-supplier bound to the ternary source gives a
bound linear in its exponent on m² log m for direct Mersenne children. -/
theorem ternary_source_log_budget : ∃ N : ℕ, ∀ {e : ℕ} {T : Finset ℕ},
    (∀p∈T,p.Prime) → (∀p∈T, ∃j : ℕ, p+1=2^j) → (∀p∈T,p∣3^e+1) → N≤T.card →
    (T.card:ℝ)^2 * Real.log T.card ≤ 7*(2*(e:ℝ)+1) := by
  obtain ⟨N,hN⟩ := common_supplier_log_budget
  refine ⟨N,?_⟩
  intro e T primes heads divides big
  have cost := hN (by positivity : 0<3^e+1) primes heads divides big
  have three : 3^e≤2^(2*e) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3≤2^2) e
  have d : 3^e+1≤2^(2*e+1) := by
    rw [pow_succ]
    have : 0<2^(2*e) := by positivity
    omega
  have dR : (((3^e+1 : ℕ):ℝ)) ≤ (2:ℝ)^(2*e+1) := by exact_mod_cast d
  have log := Real.log_le_log (by positivity) dR
  rw [Real.log_pow] at log
  push_cast at log cost
  apply (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
  nlinarith only [cost,log]
/-- The logarithmic budget applies to every family of simple Mersenne primes
in a unitary perfect number, independently of the repeated prime or its valuation. -/
theorem mersenne_log_budget : ∃ N : ℕ, ∀ {n : ℕ} {T : Finset ℕ},
    Erdos1052.IsUnitaryPerfect n → T⊆n.primeFactors → (∀p∈T,n.factorization p=1) →
    (∀p∈T, ∃j : ℕ, p+1=2^j) → N≤T.card →
    (T.card:ℝ)^2*Real.log T.card ≤ 6*((n.factorization 2:ℝ)+1) := by
  obtain ⟨N,hN⟩ := large_prime_sum
  refine ⟨N, ?_⟩
  intro n T hn sub simple head big
  obtain ⟨J,card,primes,sum⟩ := prime_exponents_budget hn sub simple head
  have h := hN J primes (card ▸ big)
  rw [card] at h
  have sc : ((∑j∈J,j : ℕ) : ℝ) ≤ (n.factorization 2 : ℝ)+1 := by exact_mod_cast sum
  linarith

/-- A uniform count follows throughout any fixed quadratic-growth range. -/
theorem bounded_in_quadratic_range (K : ℕ) : ∃ M : ℕ, ∀ {n : ℕ} {T : Finset ℕ},
    Erdos1052.IsUnitaryPerfect n → T⊆n.primeFactors → (∀p∈T,n.factorization p=1) →
    (∀p∈T, ∃j : ℕ, p+1=2^j) → n.factorization 2 ≤ K*T.card^2 → T.card≤M := by
  obtain ⟨N,budget⟩ := mersenne_log_budget
  obtain ⟨C,leC⟩ := exists_nat_ge (Real.exp (6*((K:ℝ)+1)))
  refine ⟨max N C,?_⟩
  intro n T hn sub simple head ha
  by_contra! big
  have hmN : N<T.card := (le_max_left _ _).trans_lt big
  have hmC : C<T.card := (le_max_right _ _).trans_lt big
  have mpos : 1≤T.card := by omega
  have mreal : (1:ℝ)≤T.card := by exact_mod_cast mpos
  have cost := budget hn sub simple head hmN.le
  have upper : (n.factorization 2 : ℝ) ≤ K*(T.card:ℝ)^2 := by exact_mod_cast ha
  have mlt : Real.exp (6*((K:ℝ)+1)) < T.card := leC.trans_lt (by exact_mod_cast hmC)
  have largelog := (Real.lt_log_iff_exp_lt (by positivity : (0:ℝ)<T.card)).mpr mlt
  have msq : (1:ℝ)≤(T.card:ℝ)^2 := one_le_pow₀ mreal
  have key := mul_lt_mul_of_pos_left largelog (by positivity : 0<(T.card:ℝ)^2)
  nlinarith only [cost,upper,msq,key]

/-- All heads small enough to descend from the fixed ternary source 3^E+1 use
distinct prime exponents at most 2E+2. -/
theorem small_source_head_count {E : ℕ} {T : Finset ℕ} (pr : ∀p∈T,p.Prime)
    (head : ∀p∈T, ∃j : ℕ, p+1=2^j) (size : ∀p∈T,p≤3^E+1) :
    T.card≤Nat.primeCounting (2*E+2) := by
  classical
  obtain ⟨k,val,inj,prime⟩ := mersenne_exponents pr head
  have three : 3^E≤2^(2*E) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3≤2^2) E
  have cap : 3^E+2≤2^(2*E+2) := by
    rw [pow_add]
    have pos : 0<2^(2*E) := by positivity
    omega
  have sub : T.image k ⊆ Nat.primesLE (2*E+2) := by
    intro j hj
    refine Nat.mem_primesLE.mpr ⟨?_,prime j hj⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [←val p hp]
    have := size p hp
    omega
  simpa only [card_image_of_injOn inj,Nat.primesLE_card_eq_primeCounting] using card_le_card sub

/-- The exact filter in the assigned H1, with all its prime factors of
multiplicity one and with its Mersenne property exposed. -/
noncomputable def uncoveredHeads (n : ℕ) : Finset ℕ := by
  classical
  exact n.primeFactors.filter (fun p => p%3=1 ∧ (∃j : ℕ,p+1=2^j) ∧
    ¬∃y∈n.primeFactors,y%3=1 ∧ ∃j : ℕ,3≤j ∧ y+1=2^j*p)

theorem uncovered_quadratic_range (K : ℕ) : ∃ M : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → (∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 2≤K*(uncoveredHeads n).card^2 → (uncoveredHeads n).card≤M := by
  classical
  obtain ⟨M,hM⟩ := bounded_in_quadratic_range K
  refine ⟨M,?_⟩
  intro n hn rep binary
  have sub : uncoveredHeads n⊆n.primeFactors := filter_subset _ _
  apply hM hn sub _ _ binary
  · intro p hp
    have prime := Nat.prime_of_mem_primeFactors (sub hp)
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (sub hp))
    have mod3 : p%3=1 := (mem_filter.mp hp).2.1
    have two : p≠2 := by omega
    by_contra ne
    have high : 2≤n.factorization p := by omega
    have := (rep p).mp ⟨prime,two,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr high⟩
    omega
  · exact fun _ hp => (mem_filter.mp hp).2.2.1

end OMA.MersennePrimeCost
#print axioms OMA.MersennePrimeCost.uncovered_quadratic_range
#print axioms OMA.MersennePrimeCost.common_supplier_log_budget
#print axioms OMA.MersennePrimeCost.small_source_head_count
#print axioms OMA.MersennePrimeCost.common_supplier_threshold
#print axioms OMA.MersennePrimeCost.ternary_source_log_budget
