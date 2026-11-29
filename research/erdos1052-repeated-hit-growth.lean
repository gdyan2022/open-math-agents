import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! Exponential and quadratic growth caused by repeated-prime hits on odd-prime divisor chains. -/

namespace RepeatedPrimeChainGrowth

def hits (r : ℕ) (f : ℕ → ℕ) (k : ℕ) :=
  ((Finset.range k).filter (fun i => r ∣ f (i+1)+1)).card

private lemma hits_succ (r : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    hits r f (k+1) = hits r f k + if r ∣ f (k+1)+1 then 1 else 0 := by
  unfold hits
  rw [Finset.range_add_one]
  by_cases h : r∣f (k+1)+1 <;> simp [Finset.filter_insert,h]

private lemma local_growth {x y r : ℕ} (hx : x.Prime) (hy : y.Prime) (hr : r.Prime)
    (hx2 : x≠2) (hy2 : y≠2) (hr2 : r≠2) (hxr : x≠r) (hd : x∣y+1) :
    (x-1) * 2 * (if r∣y+1 then r else 1) ≤ y-1 := by
  have h2x := (Nat.coprime_primes Nat.prime_two hx).mpr (Ne.symm hx2)
  obtain ⟨a,ha⟩ := hy.odd_of_ne_two hy2
  have h2 : 2∣y+1 := by omega
  have hxy := h2x.mul_dvd_of_dvd_of_dvd h2 hd
  have xpos := hx.pos
  have xsub : x-1+1=x := by omega
  split_ifs with hit
  · have h2r := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
    have hpr := (Nat.coprime_primes hx hr).mpr hxr
    have hb := Nat.le_of_dvd (by omega) ((Nat.Coprime.mul_left h2r hpr).mul_dvd_of_dvd_of_dvd hxy hit)
    have rpos := hr.two_le
    nlinarith [Nat.sub_add_cancel (by omega : 1≤y),congrArg (· * r) xsub]
  · have hb := Nat.le_of_dvd (by omega) hxy
    omega

/-- Each hit adds an extra factor of r to the standard binary growth of the chain. -/
theorem endpoint {f : ℕ → ℕ} {r k : ℕ} (hr : r.Prime) (hr2 : r≠2)
    (hpr : ∀ i≤k, (f i).Prime ∧ f i≠2 ∧ f i≠r)
    (edge : ∀i<k, f i∣f (i+1)+1) :
    (f 0-1)*2^k*r^(hits r f k) ≤ f k-1 := by
  induction k with
  | zero => simp [hits]
  | succ k ih =>
    have hk := ih (fun i hi => hpr i (by omega)) (fun i hi => edge i (by omega))
    obtain ⟨hx,hx2,hxr⟩ := hpr k (by omega)
    obtain ⟨hy,hy2,_⟩ := hpr (k+1) (by omega)
    have hs := local_growth hx hy hr hx2 hy2 hr2 hxr (edge k (by omega))
    rw [hits_succ,pow_succ]
    by_cases hit : r∣f (k+1)+1
    · simp only [hit,if_true,pow_succ] at *
      calc
        _ = ((f 0-1)*2^k*r^(hits r f k)) * (2*r) := by ring
        _ ≤ (f k-1) * (2*r) := Nat.mul_le_mul_right _ hk
        _ ≤ _ := by simpa [mul_assoc] using hs
    · simp only [hit,if_false,Nat.add_zero,mul_one] at *
      calc
        _ = ((f 0-1)*2^k*r^(hits r f k)) * 2 := by ring
        _ ≤ (f k-1)*2 := Nat.mul_le_mul_right _ hk
        _ ≤ _ := hs

private lemma cumulative_hits (r : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (∑ j ∈ Finset.range (hits r f k+1), j) ≤ ∑ j ∈ Finset.range (k+1), hits r f j := by
  induction k with
  | zero => simp [hits]
  | succ k ih =>
    rw [Finset.sum_range_succ (n:=k+1)]
    by_cases h : r ∣ f (k+1)+1
    · simp only [hits_succ r f k,h,if_true]
      rw [Finset.sum_range_succ]
      omega
    · simp only [hits_succ r f k,h,if_false,Nat.add_zero]
      omega

/-- Distinct prime divisors along the chain impose a quadratic size cost for the original n. -/
theorem number_size {f : ℕ → ℕ} {n r k : ℕ} (hn : 0<n) (hr : r.Prime) (hr2 : r≠2)
    (hpr : ∀ i≤k, (f i).Prime ∧ f i≠2 ∧ f i≠r)
    (hdiv : ∀i≤k, f i∣n) (edge : ∀i<k, f i∣f (i+1)+1) :
    (f 0-1)^(k+1)*2^(k*(k+1)/2)*r^((hits r f k)*(hits r f k+1)/2) ≤ n := by
  have mono : StrictMonoOn f (Set.Iic k) := by
    apply strictMonoOn_Iic_of_lt_succ
    intro i hi
    change f i < f (i+1)
    obtain ⟨hx,hx2,hxr⟩ := hpr i (by omega)
    obtain ⟨hy,hy2,_⟩ := hpr (i+1) (by omega)
    have hxy := (Nat.coprime_primes Nat.prime_two hx).mpr (Ne.symm hx2)
    obtain ⟨t,ht⟩ := hy.odd_of_ne_two hy2
    have h2 : 2 ∣ f (i+1)+1 := by omega
    have step := Nat.le_of_dvd (by omega) (hxy.mul_dvd_of_dvd_of_dvd h2 (edge i hi))
    have := hx.two_le
    omega
  have hprod : (∏i∈Finset.range (k+1), f i)∣n := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i hi j hj hne
      change i ∈ Finset.range (k+1) at hi
      change j ∈ Finset.range (k+1) at hj
      have hi' : i≤k := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi
      have hj' : j≤k := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hpr i hi').1 (hpr j hj').1).mpr
        (fun h => hne (mono.injOn hi' hj' h)))
    · intro i hi
      exact hdiv i (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi)
  have htotal : (∏i∈Finset.range (k+1),(f 0-1)*2^i*r^(hits r f i)) ≤ ∏i∈Finset.range (k+1), f i := by
    apply Finset.prod_le_prod'
    intro i hi
    have hi' : i≤k := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi
    exact (endpoint hr hr2 (fun j hj => hpr j (hj.trans hi')) (fun j hj => edge j (hj.trans_le hi'))).trans (Nat.sub_le _ _)
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,Finset.prod_pow_eq_pow_sum] at htotal
  rw [Finset.prod_pow_eq_pow_sum (Finset.range (k+1)) (fun i => i) (2:ℕ),Finset.sum_range_id,Nat.add_sub_cancel] at htotal
  have hh := cumulative_hits r f k
  rw [Finset.sum_range_id,Nat.add_sub_cancel] at hh
  calc
    _ = (f 0-1)^(k+1)*2^((k+1)*k/2)*r^((hits r f k+1)*(hits r f k)/2) := by
      rw [Nat.mul_comm k (k+1),Nat.mul_comm (hits r f k) (hits r f k+1)]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr.pos hh)
    _ ≤ _ := htotal
    _ ≤ n := Nat.le_of_dvd hn hprod

/-- A largest prime divisor must be supplied by the binary component or a repeated odd component. -/
theorem component_majorant {n x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hx : x∈n.primeFactors) (hx3 : 3≤x) :
    ∃ c ∈ n.primeFactors, (c=2 ∨ 2≤n.factorization c) ∧ x-1 ≤ c^(n.factorization c) := by
  let p := n.primeFactors.max' ⟨x,hx⟩
  have hp : p ∈ n.primeFactors := Finset.max'_mem _ _
  have xp : x≤p := Finset.le_max' _ _ hx
  have pp := Nat.prime_of_mem_primeFactors hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  have hprod : p ∣ ∏c∈n.primeFactors, (1+c^n.factorization c) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact pd.trans (dvd_mul_left _ _)
  obtain ⟨c,hc,hd⟩ := (pp.prime.dvd_finsetProd_iff _).mp hprod
  have hepos : 0<n.factorization c := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hc
    omega
  have hle := Nat.le_of_dvd (show 0<1+c^n.factorization c by omega) hd
  refine ⟨c,hc,?_,by omega⟩
  by_cases hc2 : c=2
  · exact Or.inl hc2
  · right
    by_contra! hl
    have he : n.factorization c=1 := by omega
    rw [he,pow_one,add_comm] at hd
    have hcp : c≤p := Finset.le_max' _ _ hc
    have h2p := (Nat.coprime_primes Nat.prime_two pp).mpr (by omega)
    obtain ⟨t,ht⟩ := (Nat.prime_of_mem_primeFactors hc).odd_of_ne_two hc2
    have h2 : 2 ∣ c+1 := by omega
    have hcontra := Nat.le_of_dvd (by omega) (h2p.mul_dvd_of_dvd_of_dvd h2 hd)
    omega

/-- In a unitary perfect number, an exceptional prime power bounds the full exponential hit cost. -/
theorem component_size {f : ℕ → ℕ} {n r k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r≠2) (hpr : ∀i≤k, (f i).Prime ∧ f i≠2 ∧ f i≠r)
    (hdiv : ∀i≤k, f i∣n) (edge : ∀i<k, f i∣f (i+1)+1) :
    ∃ c∈n.primeFactors, (c=2 ∨ 2≤n.factorization c) ∧
        (f 0-1)*2^k*r^(hits r f k) ≤ c^n.factorization c := by
  obtain ⟨hp,h2,_⟩ := hpr k le_rfl
  have hk := Nat.mem_primeFactors.mpr ⟨hp,hdiv k le_rfl,hn.2.ne'⟩
  obtain ⟨c,hc,he,hl⟩ := component_majorant hn hk (by have := hp.two_le; omega)
  exact ⟨c,hc,he,(endpoint hr hr2 hpr edge).trans hl⟩

end RepeatedPrimeChainGrowth
