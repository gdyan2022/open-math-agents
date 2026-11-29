import OMAReductions.R_Erdos1052_erdos_1052_R2

/-!
For a unitary-perfect number n, write a for the exponent of 2 in n. Two
distinct odd prime squares divide n when a is 32 modulo 64. Three distinct
odd prime squares divide n when a is 96 modulo 192. The disjoint sets of
possible primes are proved explicitly through the unitary-divisor identity.
-/
namespace UnitaryDepthFive
open Finset

set_option maxRecDepth 4096 in
/-- A depth-five exponent forces a nontrivial divisor into the fixed odd core. -/
theorem core_obstruction {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (depth : padicValNat 2 a = 5)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ q ∈ S, (1+q)) = (2*(2^a*c))*(∏ q ∈ S, q)) :
    641 ∣ c ∨ 107 ∣ c ∨ 81 ∣ c := by
  classical
  by_cases h641 : 641 ∣ c
  · exact Or.inl h641
  by_cases h107 : 107 ∣ c
  · exact Or.inr (Or.inl h107)
  right; right
  let u := ∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)
  change u*(∏ q ∈ S, (1+q)) = (2*(2^a*c))*(∏ q ∈ S,q) at balance
  have hf : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc.pos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat, add_zero]
  have hm : 2 ∈ (2^a*c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _, by positivity [hc.pos]⟩
  have hseed : 2^a+1 ∣ u := by
    simpa only [u, hf, add_comm 1] using
      (dvd_prod_of_mem (fun q => 1+q^(2^a*c).factorization q) hm)
  have hF : 641 ∣ 2^a+1 := by
    have ho : Odd (a.divMaxPow 2) := Nat.not_even_iff_odd.mp fun he =>
      (Nat.not_dvd_divMaxPow (by decide) ha.ne') (even_iff_two_dvd.mp he)
    have he := Nat.pow_padicValNat_mul_divMaxPow 2 a
    rw [depth] at he
    rw [← he, pow_mul]
    have hbase : (641:ℕ) ∣ (2:ℕ)^(2^5:ℕ)+1 := by decide
    have hnext := ho.nat_add_dvd_pow_add_pow ((2:ℕ)^(2^5:ℕ)) 1
    rw [one_pow] at hnext
    exact dvd_trans hbase hnext
  have enter {p : ℕ} (hp : p.Prime) (hn2 : ¬p∣2) (hnc : ¬p∣c)
      (hd : p ∣ u*(∏ q ∈ S, (1+q))) : p ∈ S := by
    rw [balance] at hd
    have hnb : ¬p∣2*(2^a*c) := by
      simp only [hp.dvd_mul, hn2, false_or, hnc, or_false]
      exact fun h => hn2 (hp.dvd_of_dvd_pow h)
    obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff id).mp ((hp.dvd_mul.mp hd).resolve_left hnb)
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hs q hq).1).mp hdq]
  have s641 := enter (p:=641) (by norm_num) (by decide) h641
    (dvd_mul_of_dvd_left (hF.trans hseed) _)
  have s107 := enter (p:=107) (by decide) (by decide) h107
    (dvd_mul_of_dvd_right ((by decide : 107∣1+641).trans
      (dvd_prod_of_mem (fun q => 1+q) s641)) _)
  have two_mem : ({107,641} : Finset ℕ) ⊆ S := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact s107
    · exact s641
  have d81 : 81 ∣ (2*(2^a*c))*(∏ q ∈ S, q) := by
    rw [← balance]
    apply dvd_mul_of_dvd_right
    exact (by decide : 81 ∣ ∏ r ∈ ({107,641} : Finset ℕ), (1+r)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => 1+r) two_mem)
  have sqfree : Squarefree (∏ q ∈ S,q) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro x hx y hy hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs x hx).1 (hs y hy).1).mpr hne)
    · exact fun p hp => (hs p hp).1.squarefree
  have hd := sqfree.dvd_of_squarefree_of_mul_dvd_mul_left ((by decide : 3*3 ∣ 81).trans d81)
  have hc3 : 3 ∣ c := ((Nat.prime_three.dvd_mul.mp
    ((Nat.prime_three.dvd_mul.mp hd).resolve_left (by decide))).resolve_left
      (fun h => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)))
  have hcop : Nat.Coprime 3 (∏ q ∈ S,q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply (Nat.coprime_primes Nat.prime_three (hs q hq).1).mpr
    rintro rfl
    exact (hs 3 hq).2 (dvd_mul_of_dvd_right hc3 _)
  have hn := (hcop.pow_left 4).dvd_of_dvd_mul_right d81
  change 81 ∣ 2*(2^a*c) at hn
  exact ((by decide : Nat.Coprime 81 2).pow_right a).dvd_of_dvd_mul_left
    ((by decide : Nat.Coprime 81 2).dvd_of_dvd_mul_left hn)
private lemma chain_prime {p : ℕ} (hp : p ∈ ({5,27919,55837,335021,3350209,6700417} : Finset ℕ)) : p.Prime := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem second_obstruction {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (depth : padicValNat 2 a = 5)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ q ∈ S, (1+q)) = (2*(2^a*c))*(∏ q ∈ S, q)) :
    ∃ q ∈ ({5,27919,55837,335021,3350209,6700417} : Finset ℕ), q ∣ c := by
  classical
  by_contra! hn
  let u := ∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)
  change u*(∏ q ∈ S, (1+q)) = (2*(2^a*c))*(∏ q ∈ S,q) at balance
  have hf : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc.pos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat, add_zero]
  have hm : 2 ∈ (2^a*c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _, by positivity [hc.pos]⟩
  have hseed : 2^a+1 ∣ u := by
    simpa only [u, hf, add_comm 1] using
      (dvd_prod_of_mem (fun q => 1+q^(2^a*c).factorization q) hm)
  have hF : 6700417 ∣ 2^a+1 := by
    have ho : Odd (a.divMaxPow 2) := Nat.not_even_iff_odd.mp fun he =>
      (Nat.not_dvd_divMaxPow (by decide) ha.ne') (even_iff_two_dvd.mp he)
    have he := Nat.pow_padicValNat_mul_divMaxPow 2 a
    rw [depth] at he
    rw [← he, pow_mul]
    have hbase : (6700417:ℕ) ∣ (2:ℕ)^(2^5:ℕ)+1 := by decide
    have hnext := ho.nat_add_dvd_pow_add_pow ((2:ℕ)^(2^5:ℕ)) 1
    rw [one_pow] at hnext
    exact dvd_trans hbase hnext
  have enter {p : ℕ} (hp : p.Prime) (hn2 : ¬p∣2) (hnc : ¬p∣c)
      (hd : p ∣ u*(∏ q ∈ S, (1+q))) : p ∈ S := by
    rw [balance] at hd
    have hnb : ¬p∣2*(2^a*c) := by
      simp only [hp.dvd_mul, hn2, false_or, hnc, or_false]
      exact fun h => hn2 (hp.dvd_of_dvd_pow h)
    obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff id).mp ((hp.dvd_mul.mp hd).resolve_left hnb)
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hs q hq).1).mp hdq]

  let B : Finset ℕ := {5,27919,55837,335021,3350209,6700417}
  have allB : ∀ p ∈ B, p.Prime ∧ ¬p∣2 := by
    intro p hp
    exact ⟨chain_prime hp,(by decide : ∀ r ∈ B, ¬r∣2) p hp⟩
  have seed (p : ℕ) (hp : p ∈ B) (h : p ∣ 2^a+1) : p ∈ S :=
    enter (allB p hp).1 (allB p hp).2 (hn p hp) (dvd_mul_of_dvd_left (h.trans hseed) _)
  have shift (p q : ℕ) (hp : p ∈ B) (hq : q ∈ S) (h : p ∣ 1+q) : p ∈ S :=
    enter (allB p hp).1 (allB p hp).2 (hn p hp)
      (dvd_mul_of_dvd_right (h.trans (dvd_prod_of_mem (fun r => 1+r) hq)) _)
  have h1 := seed 6700417 (by decide) hF
  have h2 := shift 3350209 6700417 (by decide) h1 (by decide)
  have h3 := shift 335021 3350209 (by decide) h2 (by decide)
  have h4 := shift 55837 335021 (by decide) h3 (by decide)
  have h5 := shift 27919 55837 (by decide) h4 (by decide)
  have hsub : ({3350209,27919} : Finset ℕ) ⊆ S := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact h2
    · exact h5
  have d25 : 25 ∣ (2*(2^a*c))*(∏ q ∈ S, q) := by
    rw [← balance]
    apply dvd_mul_of_dvd_right
    exact (by decide +kernel : 25 ∣ ∏ r ∈ ({3350209,27919} : Finset ℕ), (1+r)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => 1+r) hsub)
  have sqfree : Squarefree (∏ q ∈ S,q) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro x hx y hy hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs x hx).1 (hs y hy).1).mpr hne)
    · exact fun p hp => (hs p hp).1.squarefree

  have hd := sqfree.dvd_of_squarefree_of_mul_dvd_mul_left (show 5*5 ∣ _ by exact d25)
  have hp : Nat.Prime 5 := by decide
  have h5c := (hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_left (by decide))).resolve_left
      (fun h => (by decide : ¬5∣2) (hp.dvd_of_dvd_pow h))
  exact hn 5 (by decide) h5c

theorem two_distinct_core_primes {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (depth : padicValNat 2 a = 5)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ q ∈ S, (1+q)) = (2*(2^a*c))*(∏ q ∈ S, q)) :
    ∃ p ∈ c.primeFactors, ∃ q ∈ c.primeFactors, p ≠ q := by
  classical
  obtain ⟨q,hq,hdq⟩ := second_obstruction ha hc depth hs balance
  have hqclass : ∀ r ∈ ({5,27919,55837,335021,3350209,6700417} : Finset ℕ), r.Prime ∧ r ≠ 3 ∧ r ≠ 107 ∧ r ≠ 641 := by
    intro p hp
    exact ⟨chain_prime hp,(by decide : ∀ r ∈ ({5,27919,55837,335021,3350209,6700417} : Finset ℕ), r ≠ 3 ∧ r ≠ 107 ∧ r ≠ 641) p hp⟩
  have hqmem := Nat.mem_primeFactors.mpr ⟨(hqclass q hq).1, hdq, hc.pos.ne'⟩
  rcases core_obstruction ha hc depth hs balance with h|h|h
  · exact ⟨641,Nat.mem_primeFactors.mpr ⟨by norm_num, h, hc.pos.ne'⟩,q,hqmem,(hqclass q hq).2.2.2.symm⟩
  · exact ⟨107,Nat.mem_primeFactors.mpr ⟨by norm_num, h, hc.pos.ne'⟩,q,hqmem,(hqclass q hq).2.2.1.symm⟩
  · exact ⟨3,Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (by decide : 3 ∣ 81).trans h, hc.pos.ne'⟩,
      q,hqmem,(hqclass q hq).2.1.symm⟩
end UnitaryDepthFive
namespace UnitaryDepthFive
open Finset OMA.R_Erdos1052_erdos_1052_R2

/-- When the 2-adic order of the exponent of 2 is five, the odd part of a
unitary-perfect number contains the squares of two distinct odd primes. -/
theorem original_two_odd_prime_squares {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hd : padicValNat 2 (padicValNat 2 n) = 5) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ (p*q)^2 ∣ n := by
  let a := n.factorization 2
  let c := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
    p^n.factorization p
  have depth : padicValNat 2 a = 5 := by simpa only [a,Nat.factorization_def n Nat.prime_two] using hd
  have ha : 0 < a := by
    by_contra! h
    have ha0 : a = 0 := by omega
    simp [ha0] at depth
  obtain ⟨hc,hpower,S,_,hs,hbal,hsplit,_⟩ := decompose hn
  obtain ⟨p,hp,q,hq,hne⟩ := two_distinct_core_primes (a:=a) (c:=c) ha hc depth hs hbal
  have localPower {r : ℕ} (hr : r ∈ c.primeFactors) : r.Prime ∧ Odd r ∧ r^2 ∣ c := by
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact hc.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
    exact ⟨hpr,hpr.odd_of_ne_two hr2,(hpr.pow_dvd_iff_le_factorization hc.pos.ne').2 (hpower r hr)⟩
  obtain ⟨hpp,hpo,hpd⟩ := localPower hp
  obtain ⟨hqp,hqo,hqd⟩ := localPower hq
  have hcop := (Nat.coprime_primes hpp hqp).mpr hne
  refine ⟨p,q,hpp,hqp,hpo,hqo,hne,?_⟩
  have hpc : (p*q)^2 ∣ c := by
    rw [mul_pow]
    exact ((hcop.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd hpd hqd
  have hcn : c ∣ n := by
    rw [hsplit]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact hpc.trans hcn
end UnitaryDepthFive
/-! Numerical certificates for the new prime chains. The binary-power and Lucas
criterion helpers below follow the existing project's reduction R2.H2.R10. -/
namespace UnitaryDepthFive
private theorem pow_binary {M : Type*} [Monoid M] (z : M) (n : ℕ) :
    z^n = npowBinRec n z := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [pow_succ, npowBinRec_succ, ih]

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hp : ∀ p ∈ L, Nat.Prime p) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons p L ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp p List.mem_cons_self)).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hp r (List.mem_cons_of_mem p hr)) h))

private theorem lucas_factors (n : ℕ) (b : ZMod n) (L : List ℕ)
    (hs : L.prod = n-1)
    (hp : ∀ p ∈ L, Nat.Prime p)
    (hfull : npowBinRec (n-1) b = 1)
    (hshort : L.all (fun p => decide (npowBinRec ((n-1)/p) b ≠ 1)) = true) :
    n.Prime := by
  apply lucas_primality n b
  · rwa [pow_binary]
  · intro q hq hd
    rw [← hs] at hd
    have hmem := prime_mem_factors hq L hp hd
    rw [pow_binary]
    exact of_decide_eq_true (List.all_eq_true.mp hshort q hmem)

set_option maxRecDepth 5000 in
private theorem cert_10699921 : Nat.Prime 10699921 := by
  apply lucas_factors 10699921 26 [2,2,2,2,3,3,5,7,11,193]
  · decide +kernel
  · intro r hr
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hr
    rcases hr with ⟨_,rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 5000 in
private theorem cert_7361031152998637 : Nat.Prime 7361031152998637 := by
  apply lucas_factors 7361031152998637 2 [2,2,10303,16693,10699921]
  · decide +kernel
  · intro r hr
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact cert_10699921
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 5000 in
private theorem cert_18446744069414584321 : Nat.Prime 18446744069414584321 := by
  apply lucas_factors 18446744069414584321 7 (List.replicate 32 2 ++ [3,5,17,257,65537])
  · decide +kernel
  · intro r hr
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hr
    rcases hr with ⟨_,rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

end UnitaryDepthFive
namespace UnitaryDepthFive
open Finset OMA.R_Erdos1052_erdos_1052_R2

private def thirdGroup : Finset ℕ := {7,307,7361031152998637,18446744069414584321}

private lemma third_prime {r : ℕ} (hr : r ∈ thirdGroup) : r.Prime := by
  simp only [thirdGroup, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · decide
  · norm_num
  · exact cert_7361031152998637
  · exact cert_18446744069414584321

theorem third_square {n j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hexp : n.factorization 2 = 96*(2*j+1)) :
    ∃ r ∈ thirdGroup, r^2 ∣ n := by
  classical
  by_contra! avoid
  obtain ⟨hn0, hσ⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hn0.ne'] at hσ
  let f := fun r => 1+r^n.factorization r
  change (∏ r ∈ n.primeFactors, f r) = 2*n at hσ
  have hf {p : ℕ} (h : p ∈ thirdGroup) (hpn : p∣n) : f p = 1+p := by
    have hp := third_prime h
    have hp1 := hp.factorization_pos_of_dvd hn0.ne' hpn
    have hp2 := mt (hp.pow_dvd_iff_le_factorization hn0.ne').2 (avoid p h)
    have : n.factorization p = 1 := by omega
    simp [f,this]
  have hfdiv {p : ℕ} (hp : p.Prime) (hpn : p∣n) : f p ∣ 2*n := by
    rw [← hσ]
    exact dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0.ne'⟩)
  have step (p q : ℕ) (hp : p ∈ thirdGroup) (hq : q ∈ thirdGroup) (hqn : q ∣ n)
      (hd : p ∣ 1+q) : p ∣ n := by
    have hqf := hfdiv (third_prime hq) hqn
    rw [hf hq hqn] at hqf
    have hodd : ¬p ∣ 2 := (by decide : ∀ r ∈ thirdGroup, ¬r∣2) p hp
    exact ((third_prime hp).dvd_mul.mp (hd.trans hqf)).resolve_left hodd
  have h2n : 2∣n := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) hn0.ne').2
    (by omega) |> (by simpa using ·)
  have hbase := hfdiv Nat.prime_two h2n
  change 1+2^(n.factorization 2) ∣ 2*n at hbase
  have hseed : (18446744069414584321:ℕ) ∣ 2*n := by
    have hodd : Odd (2*j+1) := ⟨j,rfl⟩
    have hh := hodd.nat_add_dvd_pow_add_pow ((2:ℕ)^96) 1
    rw [one_pow] at hh
    rw [hexp,pow_mul,add_comm 1] at hbase
    exact dvd_trans (by decide +kernel : (18446744069414584321:ℕ) ∣ 2^96+1) (hh.trans hbase)
  have hg := (cert_18446744069414584321.dvd_mul.mp hseed).resolve_left (by decide)
  have hb := step 7361031152998637 18446744069414584321 (by decide) (by decide) hg (by decide)
  have ht := step 307 7361031152998637 (by decide) (by decide) hb (by decide)
  have hpair : ({307,18446744069414584321}:Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num,ht,hn0.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨cert_18446744069414584321,hg,hn0.ne'⟩
  have h49 : 49 ∣ 2*n := by
    rw [← hσ]
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ f hpair)
    simp only [Finset.prod_insert (by decide : 307 ∉ ({18446744069414584321}:Finset ℕ)), Finset.prod_singleton]
    rw [hf (by decide) ht, hf (by decide) hg]
    decide +kernel
  exact avoid 7 (by decide) ((by decide : Nat.Coprime 49 2).dvd_of_dvd_mul_left h49)
end UnitaryDepthFive
namespace UnitaryDepthFive
open Finset OMA.R_Erdos1052_erdos_1052_R2

set_option maxRecDepth 5000 in
/-- For exponents congruent to 96 modulo 192, three distinct odd prime squares divide n. -/
theorem three_odd_prime_squares {n j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he : n.factorization 2 = 96*(2*j+1)) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ Odd p ∧ Odd q ∧ Odd r ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ (p*q*r)^2 ∣ n := by
  classical
  let a := n.factorization 2
  let c := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
    p^n.factorization p
  have ha : 0 < a := by dsimp [a]; omega
  have hd : padicValNat 2 a = 5 := by
    rw [show a=96*(2*j+1) from he, padicValNat.mul (by decide) (by omega),
      padicValNat.eq_zero_of_not_dvd (by omega : ¬2∣2*j+1),add_zero]
    rw [show 96 = (2:ℕ)^5*3 by decide, padicValNat.mul (by decide) (by decide),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide : ¬2∣3), add_zero]
  obtain ⟨hc,hpower,S,_,hs,hbal,hdecomp,_⟩ := decompose hn
  obtain ⟨q,hq,hqd⟩ := second_obstruction (a:=a) (c:=c) ha hc hd hs hbal
  let A : Finset ℕ := {3,107,641}
  let B : Finset ℕ := {5,27919,55837,335021,3350209,6700417}
  have hpa : ∃ p ∈ A, p ∣ c := by
    rcases core_obstruction (a:=a) (c:=c) ha hc hd hs hbal with h|h|h
    · exact ⟨641,by decide,h⟩
    · exact ⟨107,by decide,h⟩
    · exact ⟨3,by decide,(by decide : 3 ∣ 81).trans h⟩
  obtain ⟨p,hp,hpd⟩ := hpa
  obtain ⟨r,hr,hrd⟩ := third_square hn he
  have hpp : p.Prime := (by decide : ∀ x ∈ A, Nat.Prime x) p hp
  have hqp := chain_prime hq
  have hrp := third_prime hr
  have cop {v w : ℕ} (hv : v.Prime) (hw : w.Prime) (hne : v ≠ w) : v.Coprime w :=
    (Nat.coprime_primes hv hw).mpr hne
  have hpq := (by decide : ∀ x ∈ A, ∀ y ∈ B, x ≠ y) p hp q hq
  have hpr := (by decide : ∀ x ∈ A, ∀ y ∈ thirdGroup, x ≠ y) p hp r hr
  have hqr := (by decide : ∀ x ∈ B, ∀ y ∈ thirdGroup, x ≠ y) q hq r hr
  have hrOdd := hrp.odd_of_ne_two ((by decide : ∀ x ∈ thirdGroup, x ≠ 2) r hr)
  have hpOdd := hpp.odd_of_ne_two ((by decide : ∀ x ∈ A, x ≠ 2) p hp)
  have hqOdd := hqp.odd_of_ne_two ((by decide : ∀ x ∈ B, x ≠ 2) q hq)
  have hcn : c ∣ n := by rw [hdecomp]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hsquare {v : ℕ} (hv : v.Prime) (hvc : v ∣ c) : v^2 ∣ n :=
    ((hv.pow_dvd_iff_le_factorization hc.pos.ne').2
      (hpower v (Nat.mem_primeFactors.mpr ⟨hv,hvc,hc.pos.ne'⟩))).trans hcn
  refine ⟨p,q,r,hpp,hqp,hrp,hpOdd,hqOdd,hrOdd,hpq,hpr,hqr,?_⟩
  rw [mul_pow,mul_pow]
  have hcop := (cop hpp hrp hpr).mul_left (cop hqp hrp hqr)
  have hsqr := (hcop.pow_left 2).pow_right 2
  rw [mul_pow] at hsqr
  exact hsqr.mul_dvd_of_dvd_of_dvd
    ((((cop hpp hqp hpq).pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd
      (hsquare hpp hpd) (hsquare hqp hqd)) hrd
end UnitaryDepthFive
#print axioms UnitaryDepthFive.three_odd_prime_squares
