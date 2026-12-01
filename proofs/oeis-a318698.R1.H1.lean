import OMAReductions.R_oeis_a318698_R1
import Mathlib

namespace OeisA318698H1

open OMA.S_oeis_a318698 OMA.R_oeis_a318698_R1

-- Section 1: Pandigital Parity Witness via Base-10 Fold

def val10 : List ℕ → ℕ → ℕ
  | [], m => m
  | d :: l, m => d + 10 * val10 l m

lemma val10_pos {m : ℕ} (hm : 0 < m) : ∀ l : List ℕ, 0 < val10 l m
  | [] => hm
  | _ :: l => by
    have := val10_pos hm l
    dsimp only [val10]
    omega

lemma le_val10 : ∀ (l : List ℕ) (m : ℕ), m ≤ val10 l m
  | [], _ => le_rfl
  | _ :: l, m => by
    have := le_val10 l m
    dsimp only [val10]
    omega

lemma digits_val10 {m : ℕ} (hm : 0 < m) :
    ∀ (l : List ℕ), (∀ d ∈ l, d < 10) →
      Nat.digits 10 (val10 l m) = l ++ Nat.digits 10 m
  | [], _ => rfl
  | d :: l, hdl => by
    have hd : d < 10 := hdl d List.mem_cons_self
    have hrest : ∀ x ∈ l, x < 10 := fun x hx => hdl x (List.mem_cons_of_mem d hx)
    have hpos : 0 < val10 l m := val10_pos hm l
    dsimp only [val10]
    rw [Nat.digits_add 10 (by decide) d (val10 l m) hd (Or.inr hpos.ne'),
      digits_val10 hm l hrest, List.cons_append]

def panList (q : ℕ) : List ℕ :=
  [q % 2, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

lemma val10_cons_mod_two (d : ℕ) (l : List ℕ) (m : ℕ) :
    val10 (d :: l) m % 2 = d % 2 := by
  dsimp only [val10]
  omega

lemma panList_lt_ten (q : ℕ) : ∀ x ∈ panList q, x < 10 := by
  intro x hx
  simp [panList] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma mem_panList_of_lt_ten (q : ℕ) {d : ℕ} (hd : d < 10) : d ∈ panList q := by
  interval_cases d <;> simp [panList]

lemma val10_panList_spec {m : ℕ} (hm : 0 < m) (q : ℕ) :
    m ≤ val10 (panList q) m ∧
      val10 (panList q) m % 2 = q % 2 ∧
      ∀ d < 10, d ∈ digits (val10 (panList q) m) := by
  refine ⟨le_val10 (panList q) m, ?_, ?_⟩
  · rw [panList, val10_cons_mod_two]
    omega
  · intro d hd
    have hpos : 0 < val10 (panList q) m := val10_pos hm (panList q)
    unfold digits
    rw [if_neg hpos.ne', digits_val10 hm (panList q) (panList_lt_ten q), List.mem_append]
    exact Or.inl (mem_panList_of_lt_ten q hd)

lemma exists_pandigital (k q : ℕ) :
    ∃ u : ℕ, k < u ∧ u % 2 = q % 2 ∧ ∀ d < 10, d ∈ digits u := by
  obtain ⟨hle, hmod, hdig⟩ := val10_panList_spec (Nat.succ_pos k) q
  exact ⟨val10 (panList q) (k + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hle, hmod, hdig⟩

noncomputable def U (k q : ℕ) : ℕ :=
  Classical.choose (exists_pandigital k q)

lemma lt_U (k q : ℕ) : k < U k q :=
  (Classical.choose_spec (exists_pandigital k q)).1

lemma U_mod_two (k q : ℕ) : U k q % 2 = q % 2 :=
  (Classical.choose_spec (exists_pandigital k q)).2.1

lemma mem_digits_U {d : ℕ} (hd : d < 10) (k q : ℕ) : d ∈ digits (U k q) :=
  (Classical.choose_spec (exists_pandigital k q)).2.2 d hd

lemma exists_mem_digits_lt_ten (u : ℕ) : ∃ d ∈ digits u, d < 10 := by
  by_cases hu : u = 0
  · subst hu
    exact ⟨0, by simp [digits], by omega⟩
  · refine ⟨u % 10, ?_, by omega⟩
    unfold digits
    rw [if_neg hu, Nat.digits_of_two_le_of_pos (by decide) (Nat.pos_of_ne_zero hu)]
    exact List.mem_cons_self

lemma shares_U_right (u k q : ℕ) : shares u (U k q) := by
  obtain ⟨d, hdu, hd10⟩ := exists_mem_digits_lt_ten u
  exact ⟨d, hdu, mem_digits_U hd10 k q⟩

lemma shares_U_left (k q v : ℕ) : shares (U k q) v := by
  obtain ⟨d, hdv, hd10⟩ := exists_mem_digits_lt_ten v
  exact ⟨d, mem_digits_U hd10 k q, hdv⟩

-- Section 2: Unconditional Eligibility, Seen-Set Invariant, and Injectivity

lemma exists_eligible (seen : Finset ℕ) (prev parity : ℕ) :
    ∃ x : ℕ, eligible seen prev parity x := by
  refine ⟨U (seen.sup id) parity, ?_, U_mod_two _ _, shares_U_right _ _ _⟩
  intro hmem
  have hle : U (seen.sup id) parity ≤ seen.sup id := Finset.le_sup (f := id) hmem
  have hlt := lt_U (seen.sup id) parity
  omega

lemma next_spec (seen : Finset ℕ) (prev parity : ℕ) :
    eligible seen prev parity (next seen prev parity) := by
  classical
  unfold next
  rw [dif_pos (exists_eligible seen prev parity)]
  exact Nat.find_spec (exists_eligible seen prev parity)

lemma next_le {seen : Finset ℕ} {prev parity y : ℕ} (hy : eligible seen prev parity y) :
    next seen prev parity ≤ y := by
  classical
  unfold next
  rw [dif_pos ⟨y, hy⟩]
  exact Nat.find_min' ⟨y, hy⟩ hy

lemma a_succ_eq (n : ℕ) : a 0 (n + 1) = next (state 0 n).2 (a 0 n) (n + 1) := by
  simp [a, state]

lemma seen_succ_eq (n : ℕ) : (state 0 (n + 1)).2 = insert (a 0 (n + 1)) (state 0 n).2 := by
  simp [a, state]

lemma a_succ_eligible (n : ℕ) : eligible (state 0 n).2 (a 0 n) (n + 1) (a 0 (n + 1)) := by
  rw [a_succ_eq]
  exact next_spec _ _ _

lemma a_mod_two : ∀ n : ℕ, a 0 n % 2 = n % 2
  | 0 => by simp [a, state]
  | n + 1 => (a_succ_eligible n).2.1

lemma mem_seen_iff : ∀ (n y : ℕ), y ∈ (state 0 n).2 ↔ ∃ m ≤ n, a 0 m = y
  | 0, y => by
    simp only [state, Finset.mem_singleton, Nat.le_zero_eq, exists_eq_left, a]
    exact eq_comm
  | n + 1, y => by
    rw [seen_succ_eq, Finset.mem_insert, mem_seen_iff n]
    constructor
    · rintro (rfl | ⟨m, hm, hmy⟩)
      · exact ⟨n + 1, le_rfl, rfl⟩
      · exact ⟨m, by omega, hmy⟩
    · rintro ⟨m, hm, hmy⟩
      by_cases hmn : m = n + 1
      · left; subst hmn; exact hmy.symm
      · right; exact ⟨m, by omega, hmy⟩

lemma a_ne_of_lt {i j : ℕ} (hij : i < j) : a 0 i ≠ a 0 j := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
  have hmem : a 0 i ∈ (state 0 k).2 := (mem_seen_iff k (a 0 i)).mpr ⟨i, by omega, rfl⟩
  have hnot : a 0 (k + 1) ∉ (state 0 k).2 := (a_succ_eligible k).1
  intro heq
  exact hnot (heq ▸ hmem)

lemma a_injective : Function.Injective (a 0) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (a_ne_of_lt hlt)
  · rfl
  · exact absurd hij.symm (a_ne_of_lt hgt)

-- Section 3: Surjectivity via Least Omitted Value and Pandigital Stepping Stone

lemma a_surjective : Function.Surjective (a 0) := by
  classical
  by_contra hnot_surj
  unfold Function.Surjective at hnot_surj
  obtain ⟨m0, hm0⟩ := not_forall.mp hnot_surj
  have hex_om : ∃ m : ℕ, ∀ n : ℕ, a 0 n ≠ m := ⟨m0, not_exists.mp hm0⟩
  let mStar : ℕ := Nat.find hex_om
  have hm_om : ∀ n : ℕ, a 0 n ≠ mStar := Nat.find_spec hex_om
  have hm_lt : ∀ x < mStar, ∃ n : ℕ, a 0 n = x := by
    intro x hx
    by_contra hnone
    exact Nat.find_min hex_om hx (not_exists.mp hnone)
  let idxOf : ℕ → ℕ := fun x => if hx : x < mStar then Classical.choose (hm_lt x hx) else 0
  let N0 : ℕ := (Finset.range mStar).sup idxOf
  have hN0_cov : ∀ x < mStar, x ∈ (state 0 N0).2 := by
    intro x hx
    have hidx_eq : a 0 (idxOf x) = x := by
      dsimp only [idxOf]
      rw [dif_pos hx]
      exact Classical.choose_spec (hm_lt x hx)
    have hidx_le : idxOf x ≤ N0 :=
      Finset.le_sup (f := idxOf) (Finset.mem_range.mpr hx)
    exact (mem_seen_iff N0 x).mpr ⟨idxOf x, hidx_le, hidx_eq⟩
  let u : ℕ := U ((state 0 N0).2.sup id) (1 - mStar % 2)
  have hu_not_N0 : u ∉ (state 0 N0).2 := by
    intro hmem
    have hle : u ≤ (state 0 N0).2.sup id := Finset.le_sup (f := id) hmem
    have hlt := lt_U ((state 0 N0).2.sup id) (1 - mStar % 2)
    change _ < u at hlt
    omega
  have hu_mod : u % 2 = 1 - mStar % 2 := by
    have := U_mod_two ((state 0 N0).2.sup id) (1 - mStar % 2)
    change u % 2 = _ at this
    omega
  -- Show u must appear in the sequence a 0
  have hu_hit : ∃ nu : ℕ, a 0 nu = u := by
    by_contra hu_not
    have hu_none : ∀ n : ℕ, a 0 n ≠ u := not_exists.mp hu_not
    let stepIdx : ℕ → ℕ := fun r => 2 * r + (1 - u % 2) + 1
    have hstep_inj : Function.Injective (fun r : ℕ => a 0 (stepIdx r)) := by
      intro r₁ r₂ heq
      have hidx := a_injective heq
      dsimp only [stepIdx] at hidx
      omega
    have hstep_le : ∀ r : ℕ, a 0 (stepIdx r) ≤ u := by
      intro r
      let n : ℕ := 2 * r + (1 - u % 2)
      change a 0 (n + 1) ≤ u
      rw [a_succ_eq]
      apply next_le
      refine ⟨?_, ?_, shares_U_right (a 0 n) _ _⟩
      · intro hmem
        obtain ⟨m, _, hm_eq⟩ := (mem_seen_iff n u).mp hmem
        exact hu_none m hm_eq
      · dsimp only [n]
        omega
    have hsub : (Finset.range (u + 2)).image (fun r => a 0 (stepIdx r)) ⊆ Finset.range (u + 1) := by
      intro y hy
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_range]
      have := hstep_le r
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hstep_inj, Finset.card_range, Finset.card_range] at hcard
    omega
  obtain ⟨nu, hnu⟩ := hu_hit
  have hN0_le_nu : N0 ≤ nu := by
    by_contra hgt
    have hmem : u ∈ (state 0 N0).2 := (mem_seen_iff N0 u).mpr ⟨nu, by omega, hnu⟩
    exact hu_not_N0 hmem
  have hnu_cov : ∀ x < mStar, x ∈ (state 0 nu).2 := by
    intro x hx
    obtain ⟨m, hm, hmx⟩ := (mem_seen_iff N0 x).mp (hN0_cov x hx)
    exact (mem_seen_iff nu x).mpr ⟨m, hm.trans hN0_le_nu, hmx⟩
  have hm_elig : eligible (state 0 nu).2 (a 0 nu) (nu + 1) mStar := by
    refine ⟨?_, ?_, ?_⟩
    · intro hmem
      obtain ⟨m, _, hm_eq⟩ := (mem_seen_iff nu mStar).mp hmem
      exact hm_om m hm_eq
    · have hnu_mod : nu % 2 = u % 2 := by
        have := a_mod_two nu
        rw [hnu] at this
        exact this.symm
      omega
    · rw [hnu]
      exact shares_U_left _ _ mStar
  have hnext_le : a 0 (nu + 1) ≤ mStar := by
    rw [a_succ_eq]
    exact next_le hm_elig
  have hnext_not_lt : ¬ a 0 (nu + 1) < mStar := by
    intro hlt
    exact (a_succ_eligible nu).1 (hnu_cov _ hlt)
  have hnext_eq : a 0 (nu + 1) = mStar := by omega
  exact hm_om (nu + 1) hnext_eq

theorem prove_H1 : OMA.R_oeis_a318698_R1.H1 :=
  ⟨a_injective, a_surjective⟩


end OeisA318698H1

theorem OMA.solution : OMA.R_oeis_a318698_R1.H1 :=
  OeisA318698H1.prove_H1
