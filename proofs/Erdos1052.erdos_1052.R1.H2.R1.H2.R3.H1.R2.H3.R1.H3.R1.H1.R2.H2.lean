import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1_H1_R2
import Mathlib

/-! The simple prime five has a bounded ordinary supplier. When the selected
root is the only repeated prime of residue two modulo three, we characterize
the prime and exponent of every odd valuation contribution to it. -/

namespace FermatOddSources
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

def shift (n u : ℕ) := 1+u^n.factorization u

theorem total {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏u∈n.primeFactors,shift n u)=2*n :=
  (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.2.ne').symm.trans
    (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).2

theorem member {n u t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (mu:u∈n.primeFactors)
    (tp:t.Prime) (nt:t≠2) (dt:t∣shift n u) : t∈n.primeFactors.erase 2 := by
  have h := dt.trans (dvd_prod_of_mem (shift n) mu)
  rw [total hn] at h
  exact mem_erase.mpr ⟨nt,Nat.mem_primeFactors.mpr ⟨tp,(tp.dvd_mul.mp h).resolve_left
    (fun d => nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp d)),hn.2.ne'⟩⟩

theorem unique {n t u v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (tp:t.Prime) (nt:t≠2)
    (one:n.factorization t=1) (mu:u∈n.primeFactors) (mv:v∈n.primeFactors)
    (du:t∣shift n u) (dv:t∣shift n v) : u=v := by
  by_contra ne
  have sub : ({u,v}:Finset ℕ)⊆n.primeFactors := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> assumption
  have h := prod_dvd_prod_of_subset _ _ (shift n) sub
  rw [prod_pair ne,total hn] at h
  have dt : t^2∣2*n := by rw [pow_two]; exact (mul_dvd_mul du dv).trans h
  have dn := (((Nat.coprime_primes tp Nat.prime_two).mpr nt).pow_left 2).dvd_of_dvd_mul_left dt
  have large := (tp.pow_dvd_iff_le_factorization hn.2.ne').mp dn
  omega

end FermatOddSources

namespace FermatMinorityFork
open Finset FermatOddSources
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

def Sparse (n z : ℕ) : Prop :=
  ∀t∈n.primeFactors.erase 2,t≠z → t%3=2 → n.factorization t=1

theorem sparse_of_support {n z : ℕ} {S : Finset ℕ}
    (hS : ∀t,t∈S ↔ t.Prime ∧ t≠2 ∧ t^2∣n) (only : ∀t∈S,t%3=2 → t=z) :
    Sparse n z := by
  intro t mt ne rem
  have m := mem_of_mem_erase mt
  have tp := Nat.prime_of_mem_primeFactors m
  have n0 := (Nat.mem_primeFactors.mp m).2.2
  have pos := tp.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors m)
  by_contra! bad
  have high : 2≤n.factorization t := by omega
  have sq := (tp.pow_dvd_iff_le_factorization n0).mpr high
  exact ne (only t ((hS t).mpr ⟨tp,ne_of_mem_erase mt,sq⟩) rem)

end FermatMinorityFork

/- A small ordinary supplier of five excludes a Fermat divisor that
supplies five, whether or not that divisor is simple. The dyadic divisor
congruence is replayed from @proxical's #65729. The last nondivisibility
uses only reduction modulo 12289. -/

namespace FermatFiveTerminal
open Finset FermatOddSources

theorem identify {n u w W : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (five : n.factorization 5=1) (mu : u∈n.primeFactors.erase 2) (du : 5∣shift n u)
    (mw : w∈n.primeFactors.erase 2) (ew : n.factorization w=1)
    (dw : 5∣w+1) (bound : w < W) : u=w ∧ n.factorization u=1 ∧ u < W := by
  have d : 5∣shift n w := by simpa only [shift,ew,pow_one,Nat.add_comm 1] using dw
  have eq := unique h (by decide : Nat.Prime 5) (by decide) five
    (mem_of_mem_erase mu) (mem_of_mem_erase mw) du d
  exact ⟨eq,eq ▸ ew,eq ▸ bound⟩

theorem fermat_divisor {a k q : ℕ} (eq : a=2^k) (high : 1 < k)
    (qp : q.Prime) (dq : q∣2^a+1) : 4*a∣q-1 := by
  have fd : q∣Nat.fermatNumber k := by simpa only [Nat.fermatNumber,←eq] using dq
  obtain ⟨u,hu⟩ := Nat.fermat_primeFactors_one_lt k q high qp fd
  refine ⟨u,?_⟩
  rw [hu,Nat.add_sub_cancel,pow_add,←eq]
  ring

private theorem last_residue : ¬12289∣(2:ℕ)^1024+1 := by decide +kernel

private theorem first_index {w : ℕ} (lo : 2≤w) (hi : w < 47637)
    (five : 5∣w+1) (div : 12288∣w-1) : w=12289 := by omega

private theorem second_index {w : ℕ} (lo : 2≤w) (hi : w < 47637)
    (five : 5∣w+1) (div : 24576∣w-1) : False := by omega

theorem no_small_fermat {a w : ℕ} (ha : 1024≤a) (ord : ordCompl[2] a=1)
    (wp : w.Prime) (low : w < 47637) (rem : w%3=1) (five : 5∣w+1) :
    ¬w∣2^a+1 := by
  intro dw
  let k := a.factorization 2
  have eq : a=2^k := LTS1052S4E.power_two_exponent ord
  have h10 : 10≤k := by
    by_contra! bad
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show k≤9 by omega)
    rw [←eq] at le
    norm_num at le
    omega
  have d4 := fermat_divisor eq (by omega) wp dw
  have cop : Nat.Coprime 3 (4*a) := by
    rw [eq]
    exact (by decide : Nat.Coprime 3 4).mul_right ((by decide : Nat.Coprime 3 2).pow_right k)
  have d3 : 3∣w-1 := by omega
  have all : 12*a∣w-1 := by simpa only [←Nat.mul_assoc] using cop.mul_dvd_of_dvd_of_dvd d3 d4
  have pos := wp.two_le
  have lim := Nat.le_of_dvd (show 0 < w-1 by omega) all
  have h12 : k < 12 := by
    by_contra! bad
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    change 2^12≤2^k at le
    rw [←eq] at le
    norm_num at le
    omega
  have opts : k=10 ∨ k=11 := by omega
  rcases opts with h|h
  · rw [h] at eq
    norm_num at eq
    rw [eq] at all dw
    have ww : w=12289 := first_index pos low five all
    exact last_residue (ww ▸ dw)
  · rw [h] at eq
    norm_num at eq
    rw [eq] at all
    exact second_index pos low five all

end FermatFiveTerminal

/-
The ordinary support of an admissible sparse exceptional set contains five. Its
shift accounts for the entire supply to three. The argument uses the sparse
Graham bound of @adammcarter, including that author's balance normalization.
The refined weights below follow the first small ordinary predecessors of
7, 11, 13, 31, 43, 61 and 127.
-/
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

namespace FermatFiveSupplier

private def weight (p : ℕ) : ℚ :=
  if p = 3 then (4/3)*(12/11)*(44/43)*(1376/1374) else
  if p = 7 then (8/7)*(14/13)*(104/102) else
  if p = 11 then (12/11)*(44/43)*(1376/1374) else
  if p = 13 then (14/13)*(104/102) else
  if p = 31 then (32/31)*(62/61)*(488/486) else
  if p = 43 then (44/43)*(1376/1374) else
  if p = 61 then (62/61)*(488/486) else
  if p = 127 then (128/127)*(762/760) else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : p.Prime) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight]
  by_cases h11 : p = 11
  · subst p; norm_num [weight]
  by_cases h13 : p = 13
  · subst p; norm_num [weight]
  by_cases h31 : p = 31
  · subst p; norm_num [weight]
  by_cases h43 : p = 43
  · subst p; norm_num [weight]
  by_cases h61 : p = 61
  · subst p; norm_num [weight]
  by_cases h127 : p = 127
  · subst p; norm_num [weight]
  simpa [weight, h3, h7, h11, h13, h31, h43, h61, h127] using one_add_le_B hp.two_le

/-- Below the first unrestricted predecessor, only five binary multipliers
need to be tested. Other multipliers have two odd factors at least c. -/
private theorem small_predecessors {c p t : ℕ} (accept : ℕ → Prop) (hp : p.Prime)
    (big : ∀ x, t ≤ x → accept x)
    (table : ∀ j : Fin 5, (c * 2 ^ (j : ℕ) - 1).Prime → accept (c * 2 ^ (j : ℕ) - 1))
    (hbin : t + 1 ≤ c * 32) (hodd : t + 1 ≤ 2 * c * c)
    (sh : (∃ i, p + 1 = c * 2 ^ i) ∨ 2 * c * c ≤ p + 1) : accept p := by
  rcases sh with ⟨i, hi⟩ | h
  · by_cases hi5 : i < 5
    · have he : c * 2 ^ i - 1 = p := by omega
      have hprime : (c * 2 ^ i - 1).Prime := by simpa only [he] using hp
      have hacc : accept (c * 2 ^ i - 1) := table ⟨i, hi5⟩ hprime
      rwa [he] at hacc
    · have hp2 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul : c * 32 ≤ c * 2 ^ i := Nat.mul_le_mul_left c hp2
      exact big p (by omega)
  · exact big p (by omega)

theorem five_in_balance {m K K' : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧ (K' : ℚ) / K *
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) : 5 ∈ P := by
  by_contra h5
  apply master hP hN hK hKK E hm weight (fun p hp => weight_bounds (hP p hp).1)
  · intro p hp c hc hd hmin hchanged
    have hp' := (hP p hp).1
    have hp2 := (hP p hp).2
    have hup := (weight_bounds hp').2
    have parentShape (hc127 : c ≤ 127) :
        (∃ i, p + 1 = c * 2 ^ i) ∨ 2 * c * c ≤ p + 1 := by
      have h2 : 2 ∣ p + 1 := by
        rcases hp'.eq_two_or_odd with he | ho
        · exact False.elim ((hP p hp).2 he)
        · omega
      apply child_cases (by omega) h2 (hP c hc).1 (hP c hc).2 hd
      intro r hr hr2 hrd
      by_cases hrN : r ∈ N
      · have := (hN r hrN).2.1
        omega
      · exact hmin r hr hr2 hrN hrd
    by_cases h3 : c = 3
    · subst c
      have h9 := (facts hP hK E).2.2.2.2.2.1 3 (by decide) (by decide)
        (small_notMem hN (by decide)) p hp
      have hne5 : p ≠ 5 := by rintro rfl; exact h5 hp
      have hchoices : p = 11 ∨ 23 ≤ p := by
        by_contra! hn
        have hsmall : p < 23 := by omega
        interval_cases p <;> first | omega | (norm_num at hp'; done)
      rcases hchoices with rfl | hlarge
      · norm_num [weight]
      · exact step_ge (by decide : 2 ≤ 23) hlarge hup (by norm_num [weight])
    by_cases h7 : c = 7
    · subst c
      have hchoices := small_predecessors (c := 7) (t := 27) (fun x => x = 13 ∨ 27 ≤ x)
        hp' (fun _ h => Or.inr h) (by intro j hj; fin_cases j <;> first | (norm_num; done) | norm_num at hj)
        (by decide) (by decide) (parentShape (by decide))
      rcases hchoices with rfl | hlarge
      · norm_num [weight]
      · exact step_ge (by decide : 2 ≤ 27) hlarge hup (by norm_num [weight])
    by_cases h11 : c = 11
    · subst c
      have hchoices := small_predecessors (c := 11) (t := 109) (fun x => x = 43 ∨ 109 ≤ x)
        hp' (fun _ h => Or.inr h) (by intro j hj; fin_cases j <;> first | (norm_num; done) | norm_num at hj)
        (by decide) (by decide) (parentShape (by decide))
      rcases hchoices with rfl | hlarge
      · norm_num [weight]
      · exact step_ge (by decide : 2 ≤ 109) hlarge hup (by norm_num [weight])
    by_cases h13 : c = 13
    · subst c
      have hchoices := small_predecessors (c := 13) (t := 103) (fun x => 103 ≤ x)
        hp' (fun _ h => h) (by intro j hj; fin_cases j <;> first | (norm_num; done) | norm_num at hj)
        (by decide) (by decide) (parentShape (by decide))
      exact step_ge (by decide : 2 ≤ 103) hchoices hup (by norm_num [weight])
    by_cases h31 : c = 31
    · subst c
      have hchoices := small_predecessors (c := 31) (t := 123) (fun x => x = 61 ∨ 123 ≤ x)
        hp' (fun _ h => Or.inr h) (by intro j hj; fin_cases j <;> first | (norm_num; done) | norm_num at hj)
        (by decide) (by decide) (parentShape (by decide))
      rcases hchoices with rfl | hlarge
      · norm_num [weight]
      · exact step_ge (by decide : 2 ≤ 123) hlarge hup (by norm_num [weight])
    by_cases h43 : c = 43
    · subst c
      have hchoices := small_predecessors (c := 43) (t := 1375) (fun x => 1375 ≤ x)
        hp' (fun _ h => h) (by intro j hj; fin_cases j <;> first | (norm_num; done) | norm_num at hj)
        (by decide) (by decide) (parentShape (by decide))
      exact step_ge (by decide : 2 ≤ 1375) hchoices hup (by norm_num [weight])
    by_cases h61 : c = 61
    · subst c
      have hchoices := small_predecessors (c := 61) (t := 487) (fun x => 487 ≤ x)
        hp' (fun _ h => h) (by intro j hj; fin_cases j <;> first | (norm_num; done) | norm_num at hj)
        (by decide) (by decide) (parentShape (by decide))
      exact step_ge (by decide : 2 ≤ 487) hchoices hup (by norm_num [weight])
    by_cases h127 : c = 127
    · subst c
      have hchoices := small_predecessors (c := 127) (t := 761) (fun x => 761 ≤ x)
        hp' (fun _ h => h) (by intro j hj; fin_cases j <;> first | (norm_num; done) | norm_num at hj)
        (by decide) (by decide) (parentShape (by decide))
      exact step_ge (by decide : 2 ≤ 761) hchoices hup (by norm_num [weight])
    exact False.elim (hchanged (by simp [weight, h3, h7, h11, h13, h31, h43, h61, h127]))
  · norm_num [weight]
  · norm_num [weight]

/-- Five belongs to the ordinary support. Among *all* prime-power components,
including two and every exceptional prime, only its shift is divisible by three. -/
theorem five_exclusive {n : ℕ} {N : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1)
    (ha : 10 ≤ padicValNat 2 n) :
    5 ∈ n.primeFactors ∧ n.factorization 5 = 1 ∧ n.factorization 3 = 1 ∧
      ∀ r ∈ n.primeFactors, 3 ∣ 1 + r ^ n.factorization r → r = 5 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hm : 10 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have E := kernel_balance h h2 hs
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p.Prime ∧ p ≠ 2 :=
    fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hMmem : ∀ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
      z.Prime ∧ z ∈ N ∧ 1 ≤ n.factorization z := fun z hz => by
    obtain ⟨h1, hzN⟩ := Finset.mem_filter.mp hz
    have hzpf := Finset.mem_of_mem_erase h1
    exact ⟨Nat.prime_of_mem_primeFactors hzpf, hzN,
      (Nat.prime_of_mem_primeFactors hzpf).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hzpf)⟩
  have hK : ∀ c : ℕ, c.Prime →
      c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z →
      c ∈ N := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hK1 : ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z ≤
      ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z) :=
    Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hNq : ∀ z ∈ N, (N.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast (hN z hz).2.2
  have hK2 : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
        (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) *
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 := by
    have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
      Finset.prod_nonneg fun z hz => by
        have := hNq z hz
        exact div_nonneg (by linarith) (by linarith)
    have hratio : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
          (1 + z ^ n.factorization z) : ℕ) : ℚ) /
        ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) ≤
        ∏ z ∈ N, (1 + 1 / (z : ℚ)) := by
      push_cast
      rw [← Finset.prod_div_distrib]
      refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
        (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
          (fun z _ => by positivity)
          (fun z _ _ => by
            have : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
            linarith))
      · positivity
      · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
        have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
        have hpow : (z : ℚ) ≤ (z : ℚ) ^ n.factorization z := by
          calc (z : ℚ) = (z : ℚ) ^ 1 := (pow_one _).symm
            _ ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
        have hzpos : (0 : ℚ) < z := by linarith
        rw [div_le_iff₀ (by linarith)]
        have : 1 / (z : ℚ) * (z : ℚ) ^ n.factorization z ≥ 1 := by
          rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hzpos]
          linarith
        nlinarith
    calc _ ≤ (∏ z ∈ N, (1 + 1 / (z : ℚ))) * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
          mul_le_mul_of_nonneg_right hratio hΛ0
      _ = ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z hz => ?_
          have := hNq z hz
          have hzpos : (z : ℚ) ≠ 0 := by linarith
          have hden : (z : ℚ) - 2 - (N.card : ℚ) ≠ 0 := by linarith
          field_simp
      _ ≤ 2101 / 2097 := hΛ
  have h5 := five_in_balance hP hN hK ⟨hK1, hK2⟩ E hm
  have h5n := Finset.mem_of_mem_erase (Finset.mem_filter.mp h5).1
  have h5not := (Finset.mem_filter.mp h5).2
  have h3not := small_notMem hN (by decide : 3 < 128)
  obtain ⟨mem, _, unique, seed, _, _, _, special⟩ := facts hP hK E
  have h3P := mem 3 (by decide) (by decide) h3not 5 h5 (by decide)
  have h3n := Finset.mem_of_mem_erase (Finset.mem_filter.mp h3P).1
  refine ⟨h5n, hs 5 h5n (by decide) h5not, hs 3 h3n (by decide) h3not, ?_⟩
  intro r hr hd
  by_cases htwo : r = 2
  · subst r
    rw [add_comm] at hd
    exact False.elim (seed 3 (by decide) (by decide) h3not hd 5 h5 (by decide))
  by_cases hrN : r ∈ N
  · have hmemb : r ∈ (n.primeFactors.erase 2).filter (fun x => x ∈ N) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨htwo, hr⟩, hrN⟩
    have hdK := hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hmemb)
    exact False.elim (special 3 (by decide) (by decide) h3not hdK 5 h5 (by decide))
  · have hmem : r ∈ (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ N) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨htwo, hr⟩, hrN⟩
    rw [hs r hr htwo hrN, pow_one, add_comm] at hd
    exact unique 3 (by decide) (by decide) h3not r hmem 5 h5 hd (by decide)

end FermatFiveSupplier

/-
Adapted from @adammcarter's three sparse-kernel path estimates
`case3_ii`, `case3_iii` and `case3_iv`. In those estimates a five supplied
by the binary seed had no ordinary supplier. Here a five with an ordinary
supplier above a prescribed cutoff receives a factor (t+1)/(t-1) instead.
The bounds hold whenever five belongs to the ordinary support.
-/
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

namespace FermatFiveBound
theorem case_ii {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h5 : 5 ∈ P) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → 415 ≤ p) (h13 : 13 ∉ P) : False := by
  have h3 := (facts hP hK E).1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 5 h5 (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    (facts hP hK E).2.2.1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 5 h5 hd (by norm_num)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 * (416 / 414) else if p = 5 then 6 / 5 * (416 / 414) else
      if p = 7 then 8 / 7 * (224 / 222) else if p = 127 then 128 / 127 * (32258 / 32256) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 * (416 / 414) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (416 / 414) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 222) := by rw [hβ]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 127 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e127 => by rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e7 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      rw [b5]
      exact step_ge (t := 415) (by norm_num) (T5 p hp hd) (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have hge : 223 ≤ p := R7 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => h13 (S1 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (S4b 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        (fun h => h13 (h ▸ hp))
      rw [b7]
      exact step_ge (t := 223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

theorem case_iii {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h5 : 5 ∈ P) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → 661 ≤ p) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (h103 : 103 ∉ P) : False := by
  have h3 := (facts hP hK E).1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 5 h5 (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    (facts hP hK E).2.2.1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 5 h5 hd (by norm_num)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h31 : 31 ∉ P := by
    intro h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h31
    have h := S_abund hP (K_pos hN hK) hKK.1 E hsub
    revert h
    decide
  have h11 : 11 ∉ P := fun h => by
    have := T3 11 h (by norm_num)
    omega
  have h17 : 17 ∉ P := fun h => by
    have := T3 17 h (by norm_num)
    omega
  have h43 : 43 ∉ P := fun h => h11 (S1 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 43 h (by norm_num))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 * (662 / 660) else if p = 5 then 6 / 5 * (662 / 660) else
      if p = 7 then 8 / 7 * (14 / 13 * (1664 / 1662)) else
      if p = 13 then 14 / 13 * (1664 / 1662) else if p = 31 then 1 else
      if p = 127 then 128 / 127 * (32258 / 32256) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 * (662 / 660) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (662 / 660) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1662)) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (1664 / 1662) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 31 → c ≠ 127 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e7 e13 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      rw [b5]
      exact step_ge (t := 661) (by norm_num) (T5 p hp hd) (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      have hge : 1663 ≤ p := R13 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => h17 (S1 17 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (fun h => h43 (S1 43 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (S4b 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        (fun h => h103 (h ▸ hp))
      rw [b13]
      exact step_ge (t := 1663) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e13 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

theorem case_iv {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h5 : 5 ∈ P) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → 47637 ≤ p) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (h103 : 103 ∈ P) : False := by
  have h3 := (facts hP hK E).1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 5 h5 (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    (facts hP hK E).2.2.1 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 5 h5 hd (by norm_num)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h31 : 31 ∉ P := by
    intro h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h31
    have h := S_abund hP (K_pos hN hK) hKK.1 E hsub
    revert h
    decide
  have h127 : 127 ∉ P := by
    intro h127
    have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h103
      · exact h127
    have h := S_abund hP (K_pos hN hK) hKK.1 E hsub
    revert h
    decide
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 * (47638 / 47636) else if p = 5 then 6 / 5 * (47638 / 47636) else
      if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))) else
      if p = 13 then 14 / 13 * (104 / 103 * (824 / 822)) else
      if p = 103 then 104 / 103 * (824 / 822) else if p = 31 then 1 else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 * (47638 / 47636) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (47638 / 47636) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 822)) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * (824 / 822) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 31 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e103 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e31, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e7 e13 e103 e31 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      rw [b5]
      exact step_ge (t := 47637) (by norm_num) (T5 p hp hd) (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 103 h103 hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : c = 103
    · subst e103
      have hge : 823 ≤ p := R103 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b103]
      exact step_ge (t := 823) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127; exact absurd hc h127
    exact absurd (bd c e3 e5 e7 e13 e103 e31 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

/-- The congruence and the bound are simultaneous. Here P consists of ordinary primes. -/
theorem five_has_small_supplier {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h5 : 5 ∈ P) :
    ∃ w ∈ P, 5 ∣ w + 1 ∧ w < 47637 ∧ w % 3 = 1 ∧ ¬ 25 ∣ w + 1 := by
  have hex : ∃ w ∈ P, 5 ∣ w + 1 ∧ w < 47637 := by
    by_contra! hno
    by_cases h13 : 13 ∈ P
    · have h7 := (facts hP hK E).1 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 13 h13 (by norm_num)
      by_cases h103 : 103 ∈ P
      · exact case_iv hP hN hK hKK E hm h5 hno h7 h13 h103
      · exact case_iii hP hN hK hKK E hm h5 (fun w hw hd => by have := hno w hw hd; omega) h7 h13 h103
    · exact case_ii hP hN hK hKK E hm h5 (fun w hw hd => by have := hno w hw hd; omega) h13
  obtain ⟨w, hw, hd, hlt⟩ := hex
  have hne5 : w ≠ 5 := by rintro rfl; norm_num at hd
  have hne3 : w ≠ 3 := by rintro rfl; norm_num at hd
  have hnot : ¬ 3 ∣ w := fun h3 =>
    hne3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hP w hw).1).mp h3).symm
  have hnext : ¬ 3 ∣ w + 1 := fun h3 => hne5
    ((facts hP hK E).2.2.1 3 (by decide) (by decide) (small_notMem hN (by decide)) w hw 5 h5 h3 (by decide))
  have hsq := (facts hP hK E).2.2.2.2.2.1 5 (by decide) (by decide) (small_notMem hN (by decide)) w hw
  exact ⟨w, hw, hd, hlt, by omega, hsq⟩

end FermatFiveBound

/- The unique ordinary supplier of five cannot also supply the repeated
Fermat divisor. The signs modulo three then force the exact parity of
the dyadic valuation of every component contributing an odd valuation
to that divisor. -/

namespace FermatOddShape
open Finset FermatOddSources FermatMinorityFork
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

private theorem pow_sign {t v : ℕ} (rem : t%3=2) (odd : Odd v) : t^v≡2 [MOD 3] := by
  have sq : t^2≡1 [MOD 3] := by change t^2%3=1%3; rw [Nat.pow_mod,rem]
  obtain ⟨k,rfl⟩ := odd
  rw [pow_succ,pow_mul]
  simpa using (sq.pow k).mul (show t≡2 [MOD 3] from rem)

theorem third_factor {C z : ℕ} (C0 : C≠0) (Cr : C%3=2)
    (zp : z.Prime) (z2 : z≠2) (zr : z%3=2) (cz : Odd (C.factorization z))
    (cb : Odd (C.factorization 2)) :
    ∃t,t.Prime ∧ t≠2 ∧ t≠z ∧ t%3=2 ∧ t∣C := by
  let c := C.factorization z
  let D := C/z^c
  have dec := Nat.ordProj_mul_ordCompl_eq_self C z
  change z^c*D=C at dec
  have D0 : D≠0 := by intro h; rw [h,mul_zero] at dec; exact C0 dec.symm
  have nz : ¬z∣D := Nat.not_dvd_ordCompl zp C0
  have no : ¬2∣z^c := ((zp.odd_of_ne_two z2).pow (n:=c)).not_two_dvd_nat
  have vz : (z^c).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd no
  have v : D.factorization 2=C.factorization 2 := by
    calc D.factorization 2=(z^c*D).factorization 2 := by
           rw [Nat.factorization_mul (pow_ne_zero _ zp.ne_zero) D0,Finsupp.add_apply,vz,zero_add]
         _=C.factorization 2 := congrArg (fun j : ℕ=>j.factorization 2) dec
  let b := D.factorization 2
  let H := D/2^b
  have dec2 := Nat.ordProj_mul_ordCompl_eq_self D 2
  change 2^b*H=D at dec2
  have no2 : ¬2∣H := Nat.not_dvd_ordCompl Nat.prime_two D0
  have bo : Odd b := by change Odd (D.factorization 2); rwa [v]
  have signs := ((pow_sign zr cz).mul (pow_sign (t:=2) (by decide) bo)).trans
    (show 2*2≡1 [MOD 3] by decide)
  have all := signs.mul_right H
  change (z^c*2^b*H)%3=(1*H)%3 at all
  rw [mul_assoc,dec2,dec,one_mul] at all
  obtain ⟨t,tp,dh,tr⟩ := exists_prime_mod3 H (all.symm.trans Cr)
  have dd : t∣D := dec2 ▸ dh.mul_left _
  exact ⟨t,tp,fun e => no2 (e ▸ dh),fun e => nz (e ▸ dd),tr,dec ▸ dd.mul_left _⟩

private theorem index_ten {a : ℕ} (ha : 1024≤a) (ord : ordCompl[2] a=1) :
    10≤a.factorization 2 := by
  have eq := LTS1052S4E.power_two_exponent ord
  by_contra! bad
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show a.factorization 2≤9 by omega)
  rw [←eq] at le
  norm_num at le
  omega

private theorem greater {a z : ℕ} (ha : 1024≤a) (ord : ordCompl[2] a=1)
    (zp : z.Prime) (dz : z∣2^a+1) : 4763 < z := by
  have eq := LTS1052S4E.power_two_exponent ord
  have ten := index_ten ha ord
  have da : 1024∣a := by
    have hh := pow_dvd_pow (2:ℕ) ten
    rwa [←eq] at hh
  have dz4 := FermatFiveTerminal.fermat_divisor eq (by omega) zp dz
  have div : 4096∣z-1 := (Nat.mul_dvd_mul_left 4 da).trans dz4
  have pos := zp.two_le
  by_contra! low
  have exactz : z=4097 := by omega
  have factor : 17∣z := by rw [exactz]; decide
  have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) zp).mp factor
  omega

private theorem shape {u e : ℕ} (ou : Odd u) (four : 4∣1+u^e) :
    u%4=3 ∧ Odd e := by
  have uodd := Nat.odd_iff.mp ou
  have rem : u%4=3 := by
    by_contra no
    have m : u≡1 [MOD 4] := by change u%4=1%4; omega
    have p := m.pow e
    simp only [one_pow] at p
    change u^e%4=1%4 at p
    omega
  refine ⟨rem,?_⟩
  apply Nat.not_even_iff_odd.mp
  rintro ⟨k,hk⟩
  have sq : u^2≡1 [MOD 4] := by change u^2%4=1%4; rw [Nat.pow_mod,rem]
  have ps := sq.pow k
  rw [one_pow,←pow_mul] at ps
  have eq : e=2*k := by omega
  rw [←eq] at ps
  change u^e%4=1%4 at ps
  omega

theorem all {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 1024≤padicValNat 2 n) (ord : ordCompl[2] (padicValNat 2 n)=1)
    (zp : z.Prime) (z24 : z%24=17) (seed : z∣2^padicValNat 2 n+1)
    (sp : Sparse n z) (five : n.factorization 5=1) (three : n.factorization 3=1)
    (exclusive : ∀r∈n.primeFactors,3∣shift n r → r=5)
    (supplier : ∃w∈n.primeFactors.erase 2,n.factorization w=1 ∧ 5∣w+1 ∧ w < 47637) :
    ∀u∈n.primeFactors.erase 2,Odd ((shift n u).factorization z) →
      Even ((shift n u).factorization 2) ∧ u%4=3 ∧ Odd (n.factorization u) ∧
      ¬u∣2^padicValNat 2 n+1 := by
  have zlo := greater ha ord zp seed
  obtain ⟨w,mw,ew,dw,low⟩ := supplier
  intro u mu odd
  have m := mem_of_mem_erase mu
  have up := Nat.prime_of_mem_primeFactors m
  have ou := up.odd_of_ne_two (ne_of_mem_erase mu)
  let C := shift n u
  have C0 : C≠0 := by change 1+u^n.factorization u≠0; positivity
  have dz : z∣C := by
    by_contra no
    exact odd.pos.ne' (Nat.factorization_eq_zero_of_not_dvd no)
  have not5 : ¬5∣C := by
    intro d
    have id := (FermatFiveTerminal.identify h five mu d mw ew dw low).1
    have eq : C=w+1 := by change 1+u^n.factorization u=w+1; rw [id,ew,pow_one,add_comm]
    rw [eq] at dz
    have odd5 : Odd (5*z) := (by decide : Odd 5).mul (zp.odd_of_ne_two (by omega))
    have comb : 5*z∣w+1 := ((Nat.coprime_primes (by decide : Nat.Prime 5) zp).mpr
      (by omega)).mul_dvd_of_dvd_of_dvd dw dz
    have weven : 2∣w+1 := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase mw)).odd_of_ne_two
      (ne_of_mem_erase mw) |>.add_one.two_dvd
    have both := (Nat.coprime_two_left.mpr odd5).mul_dvd_of_dvd_of_dvd weven comb
    have big := Nat.le_of_dvd (by omega : 0 < w+1) both
    omega
  have u5 : u≠5 := by
    rintro rfl
    have eq : C=6 := by change 1+5^n.factorization 5=6; rw [five,pow_one]
    have := Nat.le_of_dvd (by decide : 0 < 6) (eq ▸ dz : z∣6)
    omega
  have u3 : u≠3 := by
    rintro rfl
    have eq : C=4 := by change 1+3^n.factorization 3=4; rw [three,pow_one]
    have := Nat.le_of_dvd (by decide : 0 < 4) (eq ▸ dz : z∣4)
    omega
  have not3 : ¬3∣C := fun d => u5 (exclusive u m d)
  have nup : ¬3∣u^n.factorization u := fun d => u3
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three up).mp (Nat.prime_three.dvd_of_dvd_pow d)).symm
  have rem : C%3=2 := by change ¬3∣1+u^n.factorization u at not3; dsimp [C,shift]; omega
  have even : Even (C.factorization 2) := by
    by_contra bad
    obtain ⟨t,tp,t2,tz,tr,td⟩ := third_factor C0 rem zp (by omega) (by omega) odd
      (Nat.not_even_iff_odd.mp bad)
    have mt := member h m tp t2 td
    have et := sp t mt tz tr
    have pay : 3∣shift n t := by rw [shift,et,pow_one]; omega
    exact not5 ((exclusive t (mem_of_mem_erase mt) pay) ▸ td)
  have C2 : 2∣C := by
    change 2∣1+u^n.factorization u
    rw [add_comm]
    exact (show Odd (u^n.factorization u) from ou.pow).add_one.two_dvd
  have pos := Nat.prime_two.factorization_pos_of_dvd C0 C2
  have four : 4∣C := (Nat.prime_two.pow_dvd_iff_le_factorization C0).mpr
    (show 2≤C.factorization 2 by obtain ⟨j,hj⟩ := even; omega)
  obtain ⟨r,oe⟩ := shape ou four
  refine ⟨even,r,oe,?_⟩
  intro du
  have eq := LTS1052S4E.power_two_exponent ord
  have k := index_ten ha ord
  have div := FermatFiveTerminal.fermat_divisor eq (by omega) up du
  have div4 : 4∣u-1 := (dvd_mul_right 4 _).trans div
  omega

end FermatOddShape

/- A bounded ordinary supplier of five and the residue, exponent, and
source restrictions on every odd contribution to the repeated Fermat
divisor. The conversion to the normalized product equation follows
@adammcarter's sparse balance in R1.H2.R1. -/

namespace FermatH2Strong
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private theorem bounded {n : ℕ} {N : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1)
    (ha : 10 ≤ padicValNat 2 n) :
    ∃w∈n.primeFactors.erase 2,n.factorization w=1 ∧ 5∣w+1 ∧ w < 47637 ∧ w%3=1 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hm : 10 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have E := kernel_balance h h2 hs
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p.Prime ∧ p ≠ 2 :=
    fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hMmem : ∀ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
      z.Prime ∧ z ∈ N ∧ 1 ≤ n.factorization z := fun z hz => by
    obtain ⟨h1, hzN⟩ := Finset.mem_filter.mp hz
    have hzpf := Finset.mem_of_mem_erase h1
    exact ⟨Nat.prime_of_mem_primeFactors hzpf, hzN,
      (Nat.prime_of_mem_primeFactors hzpf).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hzpf)⟩
  have hK : ∀ c : ℕ, c.Prime →
      c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z →
      c ∈ N := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hK1 : ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z ≤
      ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z) :=
    Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hNq : ∀ z ∈ N, (N.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast (hN z hz).2.2
  have hK2 : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
        (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) *
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 := by
    have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
      Finset.prod_nonneg fun z hz => by
        have := hNq z hz
        exact div_nonneg (by linarith) (by linarith)
    have hratio : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
          (1 + z ^ n.factorization z) : ℕ) : ℚ) /
        ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) ≤
        ∏ z ∈ N, (1 + 1 / (z : ℚ)) := by
      push_cast
      rw [← Finset.prod_div_distrib]
      refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
        (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
          (fun z _ => by positivity)
          (fun z _ _ => by
            have : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
            linarith))
      · positivity
      · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
        have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
        have hpow : (z : ℚ) ≤ (z : ℚ) ^ n.factorization z := by
          calc (z : ℚ) = (z : ℚ) ^ 1 := (pow_one _).symm
            _ ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
        have hzpos : (0 : ℚ) < z := by linarith
        rw [div_le_iff₀ (by linarith)]
        have : 1 / (z : ℚ) * (z : ℚ) ^ n.factorization z ≥ 1 := by
          rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hzpos]
          linarith
        nlinarith
    calc _ ≤ (∏ z ∈ N, (1 + 1 / (z : ℚ))) * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
          mul_le_mul_of_nonneg_right hratio hΛ0
      _ = ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z hz => ?_
          have := hNq z hz
          have hzpos : (z : ℚ) ≠ 0 := by linarith
          have hden : (z : ℚ) - 2 - (N.card : ℚ) ≠ 0 := by linarith
          field_simp
      _ ≤ 2101 / 2097 := hΛ
  have h5 := FermatFiveSupplier.five_in_balance hP hN hK ⟨hK1, hK2⟩ E hm
  obtain ⟨w,wm,dw,low,rem,_⟩ := FermatFiveBound.five_has_small_supplier hP hN hK ⟨hK1,hK2⟩ E hm h5
  obtain ⟨mw,no⟩ := mem_filter.mp wm
  exact ⟨w,mw,hs w (mem_of_mem_erase mw) (ne_of_mem_erase mw) no,dw,low,rem⟩

theorem result : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1_H1_R2.H2 := by
  intro n hn S support sizes product a P F V ha ord three
  have hN : ∀z∈S,z.Prime ∧ 128≤z ∧ S.card+3≤z := fun z mz =>
    ⟨((support z).mp mz).1,sizes z mz⟩
  have hs : ∀r∈n.primeFactors,r≠2 → r∉S → n.factorization r=1 := by
    intro r mr r2 no
    have rp := Nat.prime_of_mem_primeFactors mr
    have pos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mr)
    by_contra! notone
    have sq := (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2≤n.factorization r by omega)
    exact no ((support r).mpr ⟨rp,r2,sq⟩)
  have ten : 10≤padicValNat 2 n := le_trans (by decide : 10≤1024) ha
  obtain ⟨_,five,_,exclusive⟩ := FermatFiveSupplier.five_exclusive hn hN product hs ten
  obtain ⟨w,mw,ew,dw,low,rem⟩ := bounded hn hN product hs ten
  have no := FermatFiveTerminal.no_small_fermat ha ord (Nat.prime_of_mem_primeFactors (mem_of_mem_erase mw))
    low rem dw
  refine ⟨⟨five,w,mw,ew,dw,low,rem,no⟩,?_⟩
  intro z _ zp z24 dz only
  exact FermatOddShape.all hn ha ord zp z24 dz (FermatMinorityFork.sparse_of_support support only)
    five three exclusive ⟨w,mw,ew,dw,low⟩

end FermatH2Strong

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1_H1_R2.H2 := FermatH2Strong.result
