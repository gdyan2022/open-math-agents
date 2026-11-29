import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4
import Mathlib

/-! # Classification with unique odd suppliers

Write the complete component at p as p ^ v_p(n). If every odd prime occurs
in just one shifted component, that shift contains its full prime power.
An ordinary parent of C is at least 2*C-1. Graham's path-product argument
then bounds the abundance by contributions from the Mersenne terminals.
For even binary exponents at least ten, the binary component must supply 5,
which in turn supplies 3. The remaining possible small paths are decided
by the presence of the complete components 13 and 103 and by exact lower
bounds on their parents. The two tightest estimates are 776704/388355 < 2.
The small binary exponents leave exactly 6, 60 and 87360.

S. W. Graham classified unitary perfect numbers with odd squarefree part
(Fibonacci Quarterly, 1989). Here arbitrary odd prime valuations from a
single supplier are permitted throughout. We reuse the path-product
inequality formalized by @adammcarter in 7f4bb38f16c, the excess sum
and odd-exponent tail from @drdedge in f760c64526, the R2 small-exponent
classification by @ubuwaits, and the divisor-product lemmas from its parent
chain. The split into square witnesses and common suppliers is @ryansolves'
reduction #45416. -/

namespace SquareGrahamBase

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n≠0) :
    ∏p∈n.primeFactors,p^n.factorization p=n :=
  OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn

theorem prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏p∈n.primeFactors,(1+p^n.factorization p)=2*n :=
  (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2

theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2∣n := by
  by_contra h
  have e := Nat.factorization_eq_zero_of_not_dvd h
  rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with rfl|rfl|rfl <;>
    exact h (by decide)

theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

end SquareGrahamBase

namespace SevenFrontier
open Finset

theorem sum_excess_product (L : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ L, 1 ≤ w q) :
    (1 - ∑q ∈ L, (w q - 1)) * (∏q ∈ L,w q) ≤ 1 := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    have hq1 := hw q (Finset.mem_insert_self q L)
    have hL (j) (hj : j∈L) := hw j (Finset.mem_insert_of_mem hj)
    have hS : 0 ≤ ∑j∈L,(w j-1) := Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hL j hj))
    have hP : 0 ≤ ∏j∈L,w j := Finset.prod_nonneg (fun j hj => le_trans zero_le_one (hL j hj))
    have hD := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1)
       (add_nonneg (sub_nonneg.mpr hq1) hS)) hP
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    nlinarith only [ih hL,hD]

set_option maxHeartbeats 1200000 in
private theorem sum_fourfold (f : ℕ → ℚ) : ∀ (n : ℕ) (T : Finset ℕ) (x : ℚ),
    T.card=n → 0<x → (∀q∈T,x≤f q) →
    (∀q∈T,∀r∈T,q<r → 4*f q≤f r) →
    (∑q∈T, 2/f q) ≤ 8/(3*x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T x card hx _ _
    rw [Finset.card_eq_zero.mp card, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T x card hx lo step
    have ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q,hq,small⟩ : ∃q∈T,∀r∈T,q≤r :=
      ⟨T.min' ne, Finset.min'_mem T ne, fun r hr => Finset.min'_le T r hr⟩
    have fq : 0<f q := hx.trans_le (lo q hq)
    have rest := ih (T.erase q) (4*f q)
      (by rw [Finset.card_erase_of_mem hq, card]; rfl) (by positivity)
      (fun r hr => step q hq r (Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne (small r (Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr).symm))
      (fun y hy z hz => step y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz))
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2/f q + (∑r∈T.erase q,2/f r) ≤ 2/f q+8/(3*(4*f q)) := add_le_add_right rest _
      _ = 8/(3*f q) := by field_simp [ne_of_gt fq]; ring
      _ ≤ 8/(3*x) := by
        rw [div_le_div_iff₀ (by positivity : 0<3*f q) (by positivity : 0<3*x)]
        linarith [lo q hq]

theorem mersenne_excess_sum {M : Finset ℕ} {e : ℕ} (he : 2≤e)
    (hm : ∀ p∈M, ∃ k:ℕ, e≤k ∧ k%2=1 ∧ p+1=2^k) :
    (∑p∈M, 2/((p:ℚ)-1)) ≤ 8/(3*((2:ℚ)^e-2)) := by
  have cap : 4≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) he
  have cap' : (4:ℚ)≤(2:ℚ)^e := by exact_mod_cast cap
  refine sum_fourfold (fun p:ℕ => (p:ℚ)-1) M.card M ((2:ℚ)^e-2) rfl (by linarith) ?_ ?_
  · intro p hp
    obtain ⟨k,hk,_,eq⟩ := hm p hp
    have h : (2:ℕ)^e≤p+1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide : 0<2) hk
    have h' : (2:ℚ)^e≤(p:ℚ)+1 := by exact_mod_cast h
    linarith
  · intro p hp r hr pr
    obtain ⟨k,_,hk,eq⟩ := hm p hp
    obtain ⟨j,_,hj,er⟩ := hm r hr
    have lt : k<j := by
      by_contra! kj
      have zz := Nat.pow_le_pow_right (by decide : 0<2) kj
      omega
    have kj : k+2≤j := by omega
    have jump : (4:ℕ)*(p+1)≤r+1 := calc
      4*(p+1) = (2:ℕ)^(k+2) := by rw [eq,pow_add]; ring
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) kj
      _ = r+1 := er.symm
    have z : (4:ℚ)*((p:ℚ)+1)≤(r:ℚ)+1 := by exact_mod_cast jump
    linarith

end SevenFrontier

namespace SquareSourceForest
open Finset SevenFrontier
open SquareGrahamBase (path_bound B_step one_add_le_B)

def W (c : ℕ) : ℚ := ((c:ℚ)+1)/(c-1)

theorem mersenne_exponent {C k p e : ℕ} (hp : p.Prime) (_ep : 0<e)
    (eq : C=p^e) (pow : C+1=2^k) (sz : 3<C) : k%2=1 := by
  by_contra! notOdd
  have k2 : 2∣k := ⟨k/2,by omega⟩
  obtain ⟨t,kt⟩ := k2
  let X := 2^t
  have form : C+1=X*X := by
    dsimp only [X]
    rw [pow,kt,←pow_add,show 2*t=t+t by omega]
  have x3 : 3≤X := by
    by_contra! small
    have h := Nat.mul_le_mul small small
    nlinarith
  have oddX : 2∣X := dvd_pow_self 2 (by intro h; rw [h] at kt; simp [kt] at pow; omega)
  have pair : C=(X-1)*(X+1) := by
    have he := Nat.sub_add_cancel (show 1≤X by omega)
    nlinarith only [form,congrArg (·*X) he,he]
  have l : 1<X-1 := by omega
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd l.ne'
  obtain ⟨s,sp,sd⟩ := Nat.exists_prime_and_dvd (show X+1≠1 by omega)
  have left : r∣p^e := eq ▸ pair ▸ rd.mul_right _
  have right : s∣p^e := eq ▸ pair ▸ sd.mul_left _
  have re := (Nat.prime_dvd_prime_iff_eq rp hp).mp (rp.dvd_of_dvd_pow left)
  have se := (Nat.prime_dvd_prime_iff_eq sp hp).mp (sp.dvd_of_dvd_pow right)
  rw [re] at rd
  rw [se] at sd
  have d : p∣2 := by
    have hf : X+1=(X-1)+2 := by omega
    rw [hf] at sd
    exact (Nat.dvd_add_right rd).mp sd
  have ptwo := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d
  rw [ptwo] at sd
  omega

theorem strip {P : Finset ℕ} {p : ℕ} {β : ℕ → ℚ} {C : ℚ}
    (nonneg : ∀t∈P,0≤β t) (one : 1≤C) (atp : p∈P → β p≤C) :
    (∏t∈P,β t)≤C*(∏t∈P.erase p,β t) := by
  by_cases mem : p∈P
  · rw [←mul_prod_erase P β mem]
    exact mul_le_mul_of_nonneg_right (atp mem) (prod_nonneg (fun t ht => nonneg t (mem_of_mem_erase ht)))
  rw [erase_eq_of_notMem mem]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right one (prod_nonneg nonneg)

/-- The source component of 3 receives no ordinary edge. If 3 itself is
absent as a component, its factor can be removed from the bound. -/
theorem cap {P : Finset ℕ} (ord : ∀C∈P,Odd C ∧ 3≤C ∧ IsPrimePow C)
    (chooseChild : ∀x∈P, (¬∃k : ℕ,x+1=2^k) → ∃c∈P,c∣x+1)
    (unique : ∀c∈P,∀x∈P,∀y∈P,c∣x+1 → c∣y+1 → x=y)
    (bare : 3∉P ∨ ∀x∈P,¬3∣x+1) :
    (∏x∈P,(1+1/(x:ℚ))) ≤ (if 3∈P then (4/3:ℚ) else 1)*(1344/925) := by
  classical
  let β (p : ℕ) : ℚ := if p=3 then 4/3 else W p
  let g (x : ℕ) := if h : ∃c∈P,c∣x+1 then h.choose else 1
  have oneOut : 1∉P := fun h => by have := (ord _ h).2.1; omega
  have index (x) (hx:x∈P) (hh:g x∈P) : g x∣x+1 := by
    by_cases h : ∃c∈P,c∣x+1
    · simpa only [g,dif_pos h] using h.choose_spec.2
    · exact (oneOut (by simpa only [g,dif_neg h] using hh)).elim
  have grow (x) (hx:x∈P) (hh:g x∈P) : 2*g x≤x+1 := by
    obtain ⟨k,hk⟩ := index x hx hh
    have ox := (ord x hx).1
    have oc := (ord _ hh).1
    have sk := (ord _ hh).2.1
    have ev : 2∣x+1 := by rcases ox with ⟨a,ha⟩; exact ⟨a+1,by omega⟩
    have ek : 2∣k := (Nat.prime_two.dvd_mul.mp (hk ▸ ev)).resolve_left oc.not_two_dvd_nat
    have kp : k≠0 := by rintro rfl; simp at hk
    have k2 : 2≤k := by omega
    simpa only [Nat.mul_comm 2 (g x),←hk] using Nat.mul_le_mul_left (g x) k2
  have bounds (x) (hx:x∈P) : 1+1/(x:ℚ)≤β x ∧ β x≤W x := by
    by_cases e : x=3
    · subst x; norm_num [β,W]
    · simpa only [β,if_neg e,W] using
        And.intro (one_add_le_B (show 2≤x by have := (ord x hx).2.1; omega)) (le_refl (W x))
  let L := P.filter (fun x => g x∉P)
  have sub : L⊆P := filter_subset _ _
  have bound : (∏x∈P,(1+1/(x:ℚ)))≤∏x∈L,β x :=
    path_bound g β P.card P rfl (fun x hx => by have := (ord x hx).2.1; omega)
      (fun x hx hg => by have := grow x hx hg; have := (ord _ hg).2.1; omega)
      (fun x hx y hy hg e => unique _ hg x hx y hy (index x hx hg) (e ▸ index y hy (e ▸ hg)))
      (fun x hx => (bounds x hx).1) (by
        intro x hx hg
        have ne : g x≠3 := by
          intro e
          rcases bare with out|no
          · exact out (e ▸ hg)
          · exact no x hx (e ▸ index x hx hg)
        simp only [β,if_neg ne]
        have h0 : 0≤1+1/((g x:ℕ):ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (bounds x hx).2 h0).trans
          (B_step (by have := (ord _ hg).2.1; omega) (grow x hx hg)))
  have terminal (x) (hx:x∈L) : ∃k:ℕ,x+1=2^k := by
    by_contra h
    obtain ⟨c,hc,d⟩ := chooseChild x (sub hx) h
    have ex : ∃c∈P,c∣x+1 := ⟨c,hc,d⟩
    exact (mem_filter.mp hx).2 (by simpa only [g,dif_pos ex] using ex.choose_spec.1)
  let A := L.erase 3
  let D := A.erase 7
  let T := D.erase 31
  have tL {x : ℕ} (hx:x∈T) : x∈L := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx))
  have far (x) (hx:x∈T) : ∃ k : ℕ,7≤k ∧ k%2=1 ∧ x+1=2^k := by
    have n31 : x≠31 := ne_of_mem_erase hx
    have n7 : x≠7 := ne_of_mem_erase (mem_of_mem_erase hx)
    have n3 : x≠3 := ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx))
    have large := (ord _ (sub (tL hx))).2.1
    obtain ⟨p,e,pp,ep,eq⟩ := (isPrimePow_nat_iff _).mp (ord _ (sub (tL hx))).2.2
    obtain ⟨k,power⟩ := terminal x (tL hx)
    have odd := mersenne_exponent pp ep eq.symm power (by omega)
    have boundK : 7≤k := by
      by_contra! h
      rcases (by omega : k=1 ∨ k=3 ∨ k=5) with rfl|rfl|rfl <;> norm_num at power <;> omega
    exact ⟨k,boundK,odd,power⟩
  have tail := mersenne_excess_sum (by decide : 2≤7) far
  have positive (x) (hx:x∈L) : 1≤β x :=
    (le_add_of_nonneg_right (show 0≤1/(x:ℚ) by positivity)).trans (bounds _ (sub hx)).1
  let H : ℚ := if 3∈P then 4/3 else 1
  have h1 : 1≤H := by dsimp [H]; split <;> norm_num
  have c1 := strip (P:=L) (p:=3) (C:=H) (fun x hx => zero_le_one.trans (positive x hx)) h1 (by
    intro hp
    simp [H,sub hp,β])
  have c2 := strip (P:=A) (p:=7) (C:=4/3) (fun x hx => zero_le_one.trans (positive x (mem_of_mem_erase hx)))
    (by norm_num) (by intro; norm_num [β,W])
  have c3 := strip (P:=D) (p:=31) (C:=16/15)
    (fun x hx => zero_le_one.trans (positive x (mem_of_mem_erase (mem_of_mem_erase hx))))
    (by norm_num) (by intro; norm_num [β,W])
  have sumCap : (∑x∈T,(β x-1))≤4/189 := by
    apply le_trans _ (tail.trans_eq (by norm_num))
    apply sum_le_sum
    intro x hx
    have lo := (ord _ (sub (tL hx))).2.1
    have gt : (1:ℚ)<x := by exact_mod_cast (show 1<x by omega)
    calc
      _ ≤ W x-1 := sub_le_sub_right (bounds x (sub (tL hx))).2 1
      _ = _ := by dsimp [W]; field_simp [show (x:ℚ)-1≠0 by linarith]; ring
  have ps : 0≤∏x∈T,β x := prod_nonneg (fun x hx => zero_le_one.trans (positive x (tL hx)))
  have endBound := sum_excess_product T β (fun x hx => positive x (tL hx))
  have maxTail : (∏x∈T,β x) ≤ 189/185 := by
    nlinarith only [endBound,mul_nonneg (sub_nonneg.mpr sumCap) ps]
  change (∏x∈L,β x)≤H*(∏x∈A,β x) at c1
  change (∏x∈A,β x)≤(4/3:ℚ)*(∏x∈D,β x) at c2
  change (∏x∈D,β x)≤(16/15:ℚ)*(∏x∈T,β x) at c3
  exact bound.trans (c1.trans (mul_le_mul_of_nonneg_left
    (c2.trans (by linarith only [maxTail,c3])) (zero_le_one.trans h1)))

end SquareSourceForest

namespace SquareSourceWeights
open Finset SevenFrontier SquareSourceForest
open SquareGrahamBase (path_bound B_step B_anti one_add_le_B)

def F (x : ℕ) : ℚ := 1+1/(x:ℚ)
def wt (V : ℕ→ℚ) (x : ℕ) : ℚ := min (W x) (F x*V x)
def endpoints : Finset ℕ := {3,7,31,127}

theorem oneF (x : ℕ) : 1≤F x := le_add_of_nonneg_right (by positivity)

theorem not_two_bases {x p q : ℕ} (pp:p.Prime) (qp:q.Prime) (different:p≠q)
    (pd:p∣x) (qd:q∣x) : ¬IsPrimePow x := by
  intro h
  obtain ⟨t,e,tp,_,eq⟩ := (isPrimePow_nat_iff _).mp h
  rw [←eq] at pd qd
  have pe := (Nat.prime_dvd_prime_iff_eq pp tp).mp (pp.dvd_of_dvd_pow pd)
  have qe := (Nat.prime_dvd_prime_iff_eq qp tp).mp (qp.dvd_of_dvd_pow qd)
  exact different (pe.trans qe.symm)

theorem estimate {P : Finset ℕ} (ord : ∀C∈P,Odd C ∧ 3≤C ∧ IsPrimePow C)
    (chooseChild : ∀x∈P, (¬∃k : ℕ,x+1=2^k) → ∃c∈P,c∣x+1)
    (unique : ∀c∈P,∀x∈P,∀y∈P,c∣x+1 → c∣y+1 → x=y)
    (V : ℕ→ℚ) (one : ∀x∈P,1≤V x)
    (step : ∀x∈P,∀c∈P,c∣x+1 → wt V x≤V c)
    (M : ℕ→ℚ) (mc : ∀x∈endpoints,1≤M x) (cost : ∀x∈P,x∈endpoints → wt V x≤M x) :
    (∏x∈P,F x) ≤ (∏x∈endpoints,M x)*(3071/3070) := by
  classical
  let β := wt V
  have bounds (x) (hx:x∈P) : F x≤β x ∧ β x≤W x := by
    refine ⟨le_min (one_add_le_B (by have := (ord x hx).2.1; omega)) ?_,min_le_left _ _⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one x hx) (zero_le_one.trans (oneF x))
  let g (x : ℕ) := if h : ∃c∈P,c∣x+1 then h.choose else 1
  have oneOut : 1∉P := fun h => by have := (ord _ h).2.1; omega
  have index (x) (hx:x∈P) (hh:g x∈P) : g x∣x+1 := by
    by_cases h : ∃c∈P,c∣x+1
    · simpa only [g,dif_pos h] using h.choose_spec.2
    · exact (oneOut (by simpa only [g,dif_neg h] using hh)).elim
  have grow (x) (hx:x∈P) (hh:g x∈P) : 2*g x≤x+1 := by
    obtain ⟨k,hk⟩ := index x hx hh
    have ox := (ord x hx).1
    have oc := (ord _ hh).1
    have sk := (ord _ hh).2.1
    have ev : 2∣x+1 := by rcases ox with ⟨a,ha⟩; exact ⟨a+1,by omega⟩
    have ek : 2∣k := (Nat.prime_two.dvd_mul.mp (hk ▸ ev)).resolve_left oc.not_two_dvd_nat
    have kp : k≠0 := by rintro rfl; simp at hk
    have k2 : 2≤k := by omega
    simpa only [Nat.mul_comm 2 (g x),←hk] using Nat.mul_le_mul_left (g x) k2
  let L := P.filter (fun x => g x∉P)
  have sub : L⊆P := filter_subset _ _
  have bound : (∏x∈P,(1+1/(x:ℚ)))≤∏x∈L,β x :=
    path_bound g β P.card P rfl (fun x hx => by have := (ord x hx).2.1; omega)
      (fun x hx hg => by have := grow x hx hg; have := (ord _ hg).2.1; omega)
      (fun x hx y hy hg e => unique _ hg x hx y hy (index x hx hg) (e ▸ index y hy (e ▸ hg)))
      (fun x hx => (bounds x hx).1) (fun x hx hg => by
        have edge := step x hx (g x) hg (index x hx hg)
        exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) (show 0≤F (g x) by dsimp [F]; positivity)).trans
          (B_step (by have := (ord _ hg).2.1; omega) (grow x hx hg)))
          (mul_le_mul_of_nonneg_left edge (zero_le_one.trans (oneF (g x)))))
  have terminal (x) (hx:x∈L) : ∃k:ℕ,x+1=2^k := by
    by_contra h
    obtain ⟨c,hc,d⟩ := chooseChild x (sub hx) h
    have ex : ∃c∈P,c∣x+1 := ⟨c,hc,d⟩
    exact (mem_filter.mp hx).2 (by simpa only [g,dif_pos ex] using ex.choose_spec.1)
  let T := L \ endpoints
  have tL {x : ℕ} (hx:x∈T) : x∈L := (mem_sdiff.mp hx).1
  have far (x) (hx:x∈T) : ∃k:ℕ,13≤k ∧ k%2=1 ∧ x+1=2^k := by
    have hnot := (mem_sdiff.mp hx).2
    simp only [endpoints,mem_insert,mem_singleton,not_or] at hnot
    have large := (ord _ (sub (tL hx))).2.1
    have hp := (ord _ (sub (tL hx))).2.2
    obtain ⟨p,e,pp,ep,eq⟩ := (isPrimePow_nat_iff _).mp hp
    obtain ⟨k,power⟩ := terminal x (tL hx)
    have odd := mersenne_exponent pp ep eq.symm power (by omega)
    have b511 : x≠511 := by
      rintro rfl
      exact not_two_bases (p:=7) (q:=73) (by decide) (by decide) (by decide) (by decide) (by decide) hp
    have b2047 : x≠2047 := by
      rintro rfl
      exact not_two_bases (p:=23) (q:=89) (by decide) (by decide) (by decide) (by decide) (by decide) hp
    have boundK : 13≤k := by
      by_contra! h
      rcases (by omega : k=1 ∨ k=3 ∨ k=5 ∨ k=7 ∨ k=9 ∨ k=11) with h|h|h|h|h|h <;>
        rw [h] at power <;> norm_num at power <;> omega
    exact ⟨k,boundK,odd,power⟩
  have tail := mersenne_excess_sum (by decide : 2≤13) far
  have positive (x) (hx:x∈L) : 1≤β x := (oneF x).trans (bounds _ (sub hx)).1
  have sumCap : (∑x∈T,(β x-1))≤4/12285 := by
    apply le_trans _ (tail.trans_eq (by norm_num))
    apply sum_le_sum
    intro x hx
    have lo := (ord _ (sub (tL hx))).2.1
    have gt : (1:ℚ)<x := by exact_mod_cast (show 1<x by omega)
    calc
      _ ≤ W x-1 := sub_le_sub_right (bounds x (sub (tL hx))).2 1
      _ = _ := by dsimp [W]; field_simp [show (x:ℚ)-1≠0 by linarith]; ring
  have ps : 0≤∏x∈T,β x := prod_nonneg (fun x hx => zero_le_one.trans (positive x (tL hx)))
  have endBound := sum_excess_product T β (fun x hx => positive x (tL hx))
  have maxTail : (∏x∈T,β x) ≤ 3071/3070 := by
    nlinarith only [endBound,mul_nonneg (sub_nonneg.mpr sumCap) ps]
  let U := L ∩ endpoints
  have inc : U⊆L := inter_subset_left
  have inc2 : U⊆endpoints := inter_subset_right
  have elsewhere : L \ U=T := by ext x; simp [U,T]
  have low : (∏x∈U,β x)≤∏x∈endpoints,M x :=
    (prod_le_prod (fun x hx => zero_le_one.trans (positive x (inc hx)))
      (fun x hx => cost x (sub (inc hx)) (inc2 hx))).trans
      (prod_le_prod_of_subset_of_one_le inc2 (fun x hx => zero_le_one.trans (mc x (inc2 hx)))
        (fun x hx _ => mc x hx))
  have eq := prod_sdiff (f:=β) inc
  rw [elsewhere] at eq
  apply bound.trans
  rw [←eq,mul_comm]
  exact mul_le_mul low maxTail ps (prod_nonneg (fun x hx => zero_le_one.trans (mc x hx)))

end SquareSourceWeights

namespace SquareSourceActual
open Finset
open SquareGrahamBase (prod_eq_two_mul prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect two_pow_of_no_odd_prime)

def C (n p : ℕ) := p^n.factorization p
def ordinary (n : ℕ) := (n.primeFactors.erase 2).image (C n)
def Collision (n : ℕ) : Prop :=
  ∃r∈n.primeFactors, r≠2 ∧ ∃p∈n.primeFactors, ∃q∈n.primeFactors,
    p≠q ∧ r∣1+C n p ∧ r∣1+C n q

private theorem exponent {n p : ℕ} (hp:p∈n.primeFactors) : 0<n.factorization p :=
  (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)

private theorem base_dvd {n p : ℕ} (hp:p∈n.primeFactors) : p∣C n p :=
  dvd_pow_self _ (exponent hp).ne'

private theorem inject {n p q : ℕ} (hp:p∈n.primeFactors) (hq:q∈n.primeFactors)
    (eq : C n p=C n q) : p=q := by
  have dv := base_dvd hp
  rw [eq] at dv
  exact (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mp
    ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow dv)

theorem base_mem {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp:p∈n.primeFactors)
    (rp : r.Prime) (nr:r≠2) (dv:r∣1+C n p) : r∈n.primeFactors := by
  apply Nat.mem_primeFactors.mpr
  refine ⟨rp,?_,hn.2.ne'⟩
  have prod : r∣∏s∈n.primeFactors,(1+s^n.factorization s) :=
    dv.trans (dvd_prod_of_mem (fun s=>1+s^n.factorization s) hp)
  rw [prod_eq_two_mul hn] at prod
  exact (rp.dvd_mul.mp prod).resolve_left (fun d => nr ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d))

theorem full {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (single : ¬Collision n)
    (hp:p∈n.primeFactors) (hr:r∈n.primeFactors) (nr:r≠2) (dv:r∣1+C n p) :
    C n r∣1+C n p := by
  have rp := Nat.prime_of_mem_primeFactors hr
  have bal := congrArg (fun m:ℕ => m.factorization r) (prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (g:=fun s=>1+s^n.factorization s) (fun s _=>by positivity),
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.prime_two.factorization,Finsupp.single_eq_of_ne nr,zero_add] at bal
  have cut : (∑s∈n.primeFactors,(1+s^n.factorization s).factorization r) =
      (1+C n p).factorization r := by
    apply sum_eq_single p
    · intro s hs neq
      exact Nat.factorization_eq_zero_of_not_dvd (fun d => single ⟨r,hr,nr,p,hp,s,hs,neq.symm,dv,d⟩)
    · exact fun notmem => False.elim (notmem hp)
  exact (rp.pow_dvd_iff_le_factorization (show 1+C n p≠0 by omega)).mpr (cut.symm.trans bal).ge

theorem ratio {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (1+1/((2:ℚ)^n.factorization 2))*(∏x∈ordinary n,(1+1/(x:ℚ)))=2 := by
  let f (c : ℕ) : ℚ := 1+1/(c:ℚ)
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have reindex : (∏x∈ordinary n,f x)=∏p∈n.primeFactors.erase 2,f (C n p) :=
    prod_image (fun p hp q hq => inject (mem_of_mem_erase hp) (mem_of_mem_erase hq))
  have ni : 0<(n:ℚ) := by exact_mod_cast hn.2
  have num : (∏p∈n.primeFactors,(1+(C n p:ℚ)))=2*n := by
    exact_mod_cast prod_eq_two_mul hn
  have den : (∏p∈n.primeFactors,(C n p:ℚ))=n := by exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have id (p) (hp:p∈n.primeFactors) : f (C n p)=(1+(C n p:ℚ))/C n p := by
    have h : (0:ℚ)<C n p := by exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _ : 0<C n p)
    dsimp only [f]; field_simp; ring
  change (1+1/((2:ℚ)^n.factorization 2))*(∏x∈ordinary n,f x)=2
  rw [reindex,show (1+1/((2:ℚ)^n.factorization 2))=f (C n 2) by simp [f,C],
    mul_prod_erase n.primeFactors (fun p => f (C n p)) two]
  rw [prod_congr rfl id,prod_div_distrib,num,den]
  field_simp

theorem rule {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (single : ¬Collision n) :
    (∀x∈ordinary n, Odd x ∧ 3≤x ∧ IsPrimePow x) ∧
    (∀x∈ordinary n, (¬∃k:ℕ,x+1=2^k) → ∃c∈ordinary n,c∣x+1) ∧
    (∀c∈ordinary n,∀x∈ordinary n,∀y∈ordinary n,c∣x+1 → c∣y+1 → x=y) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨p,mp,rfl⟩ := mem_image.mp hx
    obtain ⟨nr,hp⟩ := mem_erase.mp mp
    have pp := Nat.prime_of_mem_primeFactors hp
    have ge : p≤C n p := Nat.le_self_pow (exponent hp).ne' _
    exact ⟨(pp.odd_of_ne_two nr).pow,(by have := pp.two_le; omega),
      (isPrimePow_nat_iff _).mpr ⟨p,_,pp,exponent hp,rfl⟩⟩
  · intro x hx stuck
    obtain ⟨p,mp,rfl⟩ := mem_image.mp hx
    have hp := mem_of_mem_erase mp
    by_contra! miss
    apply stuck
    apply two_pow_of_no_odd_prime
    intro r rp nr dv
    have d : r∣1+C n p := by simpa only [Nat.add_comm 1] using dv
    have hr := base_mem hn hp rp nr d
    have cm : C n r∈ordinary n := mem_image.mpr ⟨r,mem_erase.mpr ⟨nr,hr⟩,rfl⟩
    exact miss _ cm (by simpa only [Nat.add_comm 1] using full hn single hp hr nr d)
  · intro c hc x hx y hy dx dy
    obtain ⟨r,mr,rfl⟩ := mem_image.mp hc
    obtain ⟨p,mp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,mq,rfl⟩ := mem_image.mp hy
    obtain ⟨nr,hr⟩ := mem_erase.mp mr
    have implies : p=q := by
      by_contra neq
      exact single ⟨r,hr,nr,p,mem_of_mem_erase mp,q,mem_of_mem_erase mq,neq,
        by simpa only [Nat.add_comm 1] using ((base_dvd hr).trans dx),
        by simpa only [Nat.add_comm 1] using ((base_dvd hr).trans dy)⟩
    rw [implies]

/-- Abundance already rules out absence of the complete component 3 when
the binary exponent is at least two and all odd suppliers are unique. -/
theorem three_component {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (single : ¬Collision n)
    (large : 2≤n.factorization 2) : 3∈ordinary n := by
  by_contra absent
  obtain ⟨ord,child,uniq⟩ := rule hn single
  have cap := SquareSourceForest.cap ord child uniq (Or.inl absent)
  rw [if_neg absent] at cap
  have eq := ratio hn
  have power : (4:ℚ)≤2^n.factorization 2 := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) large : 4≤2^n.factorization 2)
  have head : 1+1/(2:ℚ)^n.factorization 2≤5/4 := by
    rw [add_comm,←le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    linarith
  have := mul_le_mul head cap (by exact prod_nonneg (fun _ _ => by positivity)) (by norm_num)
  linarith

theorem odd_collision {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (n.factorization 2)) (large : 5≤n.factorization 2) : Collision n := by
  by_contra single
  obtain ⟨ord,child,uniq⟩ := rule hn single
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have seed : 3∣1+C n 2 := by
    have := ha.nat_add_dvd_pow_add_pow 2 1
    simpa only [C,one_pow,Nat.add_comm 1] using this
  have three := base_mem hn two Nat.prime_three (by decide) seed
  have alone (x) (hx:x∈ordinary n) : ¬3∣x+1 := by
    obtain ⟨p,pm,rfl⟩ := mem_image.mp hx
    intro d
    exact single ⟨3,three,by decide,2,two,p,mem_of_mem_erase pm,(ne_of_mem_erase pm).symm,seed,
      by simpa only [Nat.add_comm 1] using d⟩
  have cap := SquareSourceForest.cap ord child uniq (Or.inr alone)
  rw [if_pos (three_component hn single (by omega))] at cap
  have eq := ratio hn
  have power : (32:ℚ)≤2^n.factorization 2 := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) large : 32≤2^n.factorization 2)
  have head : 1+1/(2:ℚ)^n.factorization 2≤33/32 := by
    rw [add_comm,←le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    linarith
  have := mul_le_mul head cap (by exact prod_nonneg (fun _ _ => by positivity)) (by norm_num)
  linarith

end SquareSourceActual

namespace SquareSourceSmall
open Finset SquareSourceActual
open SquareGrahamBase (prod_eq_two_mul prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect)

theorem binary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2∈n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩

/-- A prime occurring exactly once in a shift is a complete simple component
whenever all odd prime suppliers are unique. -/
theorem force {n p q k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ¬Collision n)
    (hq : q∈n.primeFactors) (src : C n q=k) (pp : p.Prime) (odd : p≠2)
    (dv : p∣1+k) (once : ¬p^2∣1+k) : p∈n.primeFactors ∧ C n p=p := by
  have d : p∣1+C n q := src ▸ dv
  have hp := base_mem hn hq pp odd d
  have whole := full hn s hq hp odd d
  rw [src] at whole
  have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have small : n.factorization p<2 := by
    by_contra! too
    exact once ((pow_dvd_pow p too).trans whole)
  exact ⟨hp,by simp [C,show n.factorization p=1 by omega]⟩

private def A (n p : ℕ) : ℚ := (1+(C n p:ℚ))/C n p

private theorem total {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏p∈n.primeFactors,A n p)=2 := by
  have num : (∏p∈n.primeFactors,(1+(C n p:ℚ)))=2*n := by exact_mod_cast prod_eq_two_mul hn
  have den : (∏p∈n.primeFactors,(C n p:ℚ))=n := by exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  simp only [A,prod_div_distrib,num,den]
  have nz : (n:ℚ)≠0 := by exact_mod_cast hn.2.ne'
  field_simp

private theorem saturated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {K : Finset ℕ}
    (sub : K⊆n.primeFactors) (mass : (∏p∈K,A n p)=2) : n.primeFactors=K := by
  apply Finset.Subset.antisymm _ sub
  intro p hp
  by_contra absent
  let T := n.primeFactors \ K
  have nonempty : T.Nonempty := ⟨p,mem_sdiff.mpr ⟨hp,absent⟩⟩
  have more : (1:ℚ)<∏q∈T,A n q := by
    simpa only [prod_const_one] using (prod_lt_prod_of_nonempty (f:=fun _=> (1:ℚ))
      (g:=A n) (fun _ _=>zero_lt_one) (fun q hq => by
        have qp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
        have pos : (0:ℚ)<C n q := by exact_mod_cast (pow_pos qp.pos _ : 0<C n q)
        rw [A,lt_div_iff₀ pos]; linarith) nonempty)
  have split := prod_sdiff (f:=A n) sub
  rw [mass,total hn] at split
  change (∏q∈T,A n q)*2=2 at split
  linarith

theorem six {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ¬Collision n)
    (a : n.factorization 2=6) : n=87360 := by
  have two := binary hn
  have c2 : C n 2=64 := by norm_num [C,a]
  obtain ⟨m5,c5⟩ := force (p:=5) hn s two c2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨m13,c13⟩ := force (p:=13) hn s two c2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨m3,c3⟩ := force (p:=3) hn s m5 c5 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨m7,c7⟩ := force (p:=7) hn s m13 c13 (by decide) (by decide) (by decide) (by decide)
  let K : Finset ℕ := {2,3,5,7,13}
  have sub : K⊆n.primeFactors := by
    intro x h
    simp only [K,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption
  have exactSet := saturated hn sub (by norm_num [K,A,c2,c3,c5,c7,c13])
  have product := prod_primeFactors_pow_self hn.2.ne'
  change (∏q∈n.primeFactors,C n q)=n at product
  rw [exactSet] at product
  simpa [K,c2,c3,c5,c7,c13] using product.symm

theorem eight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ¬Collision n)
    (a : n.factorization 2=8) : False := by
  have two := binary hn
  have c2 : C n 2=256 := by norm_num [C,a]
  obtain ⟨m257,c257⟩ := force (p:=257) hn s two c2 (by norm_num) (by decide) (by decide) (by decide)
  obtain ⟨m43,c43⟩ := force (p:=43) hn s m257 c257 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨m11,c11⟩ := force (p:=11) hn s m43 c43 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨m3,_⟩ := force (p:=3) hn s m257 c257 (by decide) (by decide) (by decide) (by decide)
  exact s ⟨3,m3,by decide,257,m257,11,m11,by decide,by rw [c257]; decide,by rw [c11]; decide⟩

theorem small {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ¬Collision n)
    (a : n.factorization 2<10) : n=6 ∨ n=60 ∨ n=87360 := by
  by_cases low : n.factorization 2<5
  · rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn low with h|h|rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have m3 : 3∈(90:ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩
      have m5 : 5∈(90:ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩
      have once (p) (pp : p.Prime) (d : p∣90) (sd : ¬p^2∣90) :
          (90:ℕ).factorization p=1 := by
        have pos := pp.factorization_pos_of_dvd (by decide : 90≠0) d
        have less := mt (pp.pow_dvd_iff_le_factorization (by decide : 90≠0)).mpr sd
        omega
      have e2 := once 2 (by decide) (by decide) (by decide)
      have e5 := once 5 (by decide) (by decide) (by decide)
      exact (s ⟨3,m3,by decide,2,binary hn,5,m5,by decide,by norm_num [C,e2],by norm_num [C,e5]⟩).elim
  by_cases odd : Odd (n.factorization 2)
  · exact (s (odd_collision hn odd (by omega))).elim
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp odd
  rcases (by omega : n.factorization 2=6 ∨ n.factorization 2=8) with h|h
  · exact Or.inr (Or.inr (six hn s h))
  · exact (eight hn s h).elim

end SquareSourceSmall

namespace SquareSourceSupply
open Finset SquareSourceActual SquareSourceSmall
open SquareGrahamBase (prod_eq_two_mul prod_primeFactors_pow_self)

theorem component {n p : ℕ} (pp : p.Prime) (m : p∈ordinary n) :
    p∈n.primeFactors ∧ C n p=p := by
  obtain ⟨q,hq,eq⟩ := mem_image.mp m
  have h := mem_of_mem_erase hq
  have qp := Nat.prime_of_mem_primeFactors h
  have pos := qp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp h).2.2 (Nat.dvd_of_mem_primeFactors h)
  have dv : q∣C n q := dvd_pow_self _ pos.ne'
  rw [eq] at dv
  obtain rfl := (Nat.prime_dvd_prime_iff_eq qp pp).mp dv
  exact ⟨h,eq⟩

theorem whole {n p x : ℕ} (pp : p.Prime) (hp : p∈ordinary n) (hx : x∈ordinary n)
    (dv : p∣x) : x=p := by
  obtain ⟨q,mq,rfl⟩ := mem_image.mp hx
  have qp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase mq)
  have pq := (Nat.prime_dvd_prime_iff_eq pp qp).mp (pp.dvd_of_dvd_pow dv)
  subst q
  exact (component pp hp).2

theorem val_le {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (mp : p∈n.primeFactors)
    (nq : q≠2) : (1+C n p).factorization q≤n.factorization q := by
  have dvd : 1+C n p∣2*n := by
    rw [←prod_eq_two_mul hn]
    exact dvd_prod_of_mem (fun s => 1+s^n.factorization s) mp
  have h := (Nat.factorization_le_iff_dvd (show 1+C n p≠0 by omega)
    (show 2*n≠0 by have := hn.2; omega)).mpr dvd q
  simpa only [Nat.factorization_mul (by decide : 2≠0) hn.2.ne',Finsupp.add_apply,
    Nat.prime_two.factorization,Finsupp.single_eq_of_ne nq,zero_add] using h

theorem actual_shift {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ¬Collision n)
    (mp : p∈n.primeFactors) (qp : q.Prime) (nq : q≠2) (dv : q∣1+C n p) :
    n.factorization q=(1+C n p).factorization q := by
  have m := base_mem hn mp qp nq dv
  have d := full hn s mp m nq dv
  exact le_antisymm ((qp.pow_dvd_iff_le_factorization (show 1+C n p≠0 by omega)).mp d)
    (val_le hn mp nq)

theorem no_nine {n x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (three : 3∈ordinary n)
    (hx : x∈ordinary n) : ¬9∣x+1 := by
  obtain ⟨q,mq,rfl⟩ := mem_image.mp hx
  obtain ⟨_,cv⟩ := component Nat.prime_three three
  have one : n.factorization 3=1 := by
    change 3^n.factorization 3=3 at cv
    exact (Nat.pow_right_injective (by decide : 2≤3)) (cv.trans (pow_one 3).symm)
  intro d
  have h : 3^2∣1+C n q := by rw [show (3:ℕ)^2=9 by decide,Nat.add_comm 1]; exact d
  have val := (Nat.prime_three.pow_dvd_iff_le_factorization (show 1+C n q≠0 by omega)).mp h
  have le := val_le (q:=3) hn (mem_of_mem_erase mq) (by decide)
  omega

theorem root {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ¬Collision n)
    (evenA : Even (n.factorization 2)) (large : 10≤n.factorization 2) :
    ∃c∈ordinary n, (c=5 ∨ 29≤c) ∧ 3∣c+1 ∧ (∀x∈ordinary n,¬c∣x+1) := by
  let B := 1+C n 2
  have two := binary hn
  have oddB : ¬2∣B := by
    have d : 2∣C n 2 := dvd_pow_self _ (show n.factorization 2≠0 by omega)
    dsimp only [B]; omega
  obtain ⟨t,ht⟩ := evenA
  have sq : C n 2=(2^t)^2 := by simp only [C,ht,pow_add,pow_two]
  have rem : B%3=2 := by
    have e : (2^t)^2=4^t := by rw [←pow_mul,Nat.mul_comm, pow_mul]; rfl
    have mod : 4^t ≡ 1 [MOD 3] := by simpa using (show 4≡1 [MOD 3] by decide).pow t
    dsimp only [B]; rw [sq,e]; change 4^t%3=1%3 at mod; omega
  have bn : B≠0 := by dsimp [B]; omega
  have factor : (∏p∈B.primeFactors,C n p)=B := by
    apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization bn).symm
    apply prod_congr rfl
    intro p mp
    have pd := Nat.dvd_of_mem_primeFactors mp
    have neq : p≠2 := by rintro rfl; exact oddB pd
    rw [C,actual_shift hn s two (Nat.prime_of_mem_primeFactors mp) neq pd]
  have good : ∃p∈B.primeFactors,(C n p)%3=2 := by
    by_contra! missing
    have each (p) (mp:p∈B.primeFactors) : C n p ≡ 1 [MOD 3] := by
      have nd : ¬3∣C n p := by
        intro d
        have dv := d.trans ((dvd_prod_of_mem (C n) mp).trans (dvd_of_eq factor))
        omega
      have bad := missing p mp
      change (C n p)%3=1%3
      omega
    have mod := Nat.ModEq.prod_one each
    rw [factor] at mod
    change B%3=1%3 at mod
    omega
  obtain ⟨p,mp,m⟩ := good
  have pp := Nat.prime_of_mem_primeFactors mp
  have pd := Nat.dvd_of_mem_primeFactors mp
  have np : p≠2 := by rintro rfl; exact oddB pd
  have pn := base_mem hn two pp np pd
  have cm : C n p∈ordinary n := mem_image.mpr ⟨p,mem_erase.mpr ⟨np,pn⟩,rfl⟩
  have cd : C n p∣B := full hn s two pn np pd
  have only (x) (hx:x∈ordinary n) : ¬C n p∣x+1 := by
    obtain ⟨q,mq,rfl⟩ := mem_image.mp hx
    have dp : p∣C n p := dvd_pow_self _ (pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pn)).ne'
    intro hd
    exact s ⟨p,pn,np,2,two,q,mem_of_mem_erase mq,(ne_of_mem_erase mq).symm,pd,
      by simpa only [Nat.add_comm 1] using dp.trans hd⟩
  have o := ((rule hn s).1 _ cm).1
  obtain ⟨u,hu⟩ := o
  have badsq (l) (fd : ∀i : Fin l, (1+i.val^2)%l≠0) (df : l∣B) : False := by
    have pos := Nat.pos_of_dvd_of_pos df (show 0<B by omega)
    have bad := fd ⟨(2^t)%l,Nat.mod_lt _ pos⟩
    have eq : B%l=(1+((2^t)%l)^2)%l := by
      dsimp only [B]; rw [sq,Nat.add_mod,Nat.pow_mod,←Nat.add_mod]
    exact bad (eq ▸ Nat.mod_eq_zero_of_dvd df)
  have size : C n p=5 ∨ 29≤C n p := by
    by_contra! fail
    rcases (by omega : C n p=11 ∨ C n p=17 ∨ C n p=23) with h|h|h
    · exact badsq 11 (by decide +kernel) (h ▸ cd)
    · have no := no_nine hn (three_component hn s (by omega)) cm
      rw [h] at no; exact no (by decide)
    · exact badsq 23 (by decide +kernel) (h ▸ cd)
  exact ⟨C n p,cm,size,by omega,only⟩

end SquareSourceSupply

namespace SquareSourcePred
open Finset SquareSourceActual SquareSourceSmall SquareSourceSupply
open SquareSourceWeights

theorem total_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {K : Finset ℕ}
    (sub : K⊆ordinary n) : (∏x∈K,F x)≤2 := by
  have h := ratio hn
  have low := prod_le_prod_of_subset_of_one_le (f:=F) sub
    (fun x _ => zero_le_one.trans (oneF x)) (fun x _ _=>oneF x)
  have pos : 0≤∏x∈ordinary n,F x := prod_nonneg (fun x _=>zero_le_one.trans (oneF x))
  have hb : (1:ℚ)≤1+1/((2:ℚ)^n.factorization 2) := le_add_of_nonneg_right (by positivity)
  change (1+1/((2:ℚ)^n.factorization 2))*(∏x∈ordinary n,F x)=2 at h
  calc
    _ ≤ ∏x∈ordinary n,F x := low
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb pos
    _ = 2 := h

theorem over31 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (m3 : 3∈ordinary n) (m5 : 5∈ordinary n) (m7 : 7∈ordinary n) (m13 : 13∈ordinary n) :
    31∉ordinary n := by
  intro m31
  have h := total_le (K:={3,5,7,13,31}) hn (by
    intro t ht; simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl <;> assumption)
  norm_num [F] at h

theorem over127 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (m3 : 3∈ordinary n) (m5 : 5∈ordinary n) (m7 : 7∈ordinary n) (m13 : 13∈ordinary n)
    (m103 : 103∈ordinary n) : 127∉ordinary n := by
  intro m127
  have h := total_le (K:={3,5,7,13,103,127}) hn (by
    intro t ht; simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  norm_num [F] at h

def admissible (simple absent : Finset ℕ) (sources : Finset (ℕ×ℕ)) (x : ℕ) : Prop :=
  3≤x ∧ x%2=1 ∧ x∉absent ∧ (∀p∈simple,p∣x → x=p) ∧
    (∀p∈simple,¬p^2∣x+1) ∧ (∀p∈absent,p∣x+1 → p^2∣x+1) ∧
    (∀s∈sources,s.1∣x+1 → x=s.2) ∧ IsPrimePow x

instance (simple absent : Finset ℕ) (sources : Finset (ℕ×ℕ)) (x : ℕ) :
    Decidable (admissible simple absent sources x) := by unfold admissible; infer_instance

theorem checked {n x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ¬Collision n)
    (hx : x∈ordinary n) {S E : Finset ℕ} {D : Finset (ℕ×ℕ)}
    (si : ∀p∈S,p.Prime ∧ p∈ordinary n)
    (ex : ∀p∈E,p.Prime ∧ p≠2 ∧ p∉ordinary n)
    (src : ∀u∈D,u.1∣x+1 → x=u.2) : admissible S E D x := by
  have h := (rule hn s).1 x hx
  refine ⟨h.2.1,Nat.odd_iff.mp h.1,fun m => (ex _ m).2.2 hx,
    fun p mp => whole (si p mp).1 (si p mp).2 hx,?_,?_,src,h.2.2⟩
  · intro p mp dv
    obtain ⟨q,mq,rfl⟩ := mem_image.mp hx
    obtain ⟨pp,hp⟩ := si p mp
    obtain ⟨pn,cp⟩ := component pp hp
    have one : n.factorization p=1 := (Nat.pow_right_injective pp.two_le) (cp.trans (pow_one p).symm)
    have np : p≠2 := by
      have size := ((rule hn s).1 p hp).2.1
      omega
    have le := val_le hn (mem_of_mem_erase mq) np
    have dp : p^2∣1+C n q := by simpa only [Nat.add_comm 1] using dv
    have hi := (pp.pow_dvd_iff_le_factorization (show 1+C n q≠0 by omega)).mp dp
    omega
  · intro p mp dv
    by_contra notsq
    obtain ⟨q,mq,rfl⟩ := mem_image.mp hx
    obtain ⟨pp,np,absent⟩ := ex p mp
    obtain ⟨m,e⟩ := force hn s (mem_of_mem_erase mq) rfl pp np
      (by simpa only [Nat.add_comm 1] using dv) (by simpa only [Nat.add_comm 1] using notsq)
    exact absent (mem_image.mpr ⟨p,mem_erase.mpr ⟨np,m⟩,e⟩)

private theorem table {c t x : ℕ} (xp : 3≤x) (_cp : 0<c) (d : c∣x+1)
    {S E : Finset ℕ} {D : Finset (ℕ×ℕ)} (hx : admissible S E D x)
    (finite : ∀k : Fin t,¬admissible S E D (c*k.val-1)) : c*t-1≤x := by
  obtain ⟨k,hk⟩ := d
  by_contra! small
  have kt : k<t := by
    by_contra! ge
    have := Nat.mul_le_mul_left c ge
    omega
  exact finite ⟨k,kt⟩ (by simpa only [←hk,Nat.add_sub_cancel] using hx)

theorem floor127 {x : ℕ} (ox : Odd x) (sz : 3≤x) (pp : IsPrimePow x) (d : 127∣x+1) :
    507≤x := by
  apply table (c:=127) (t:=4) sz (by decide) d (S:=∅) (E:=∅) (D:=∅)
  · simpa [admissible] using And.intro sz (And.intro (Nat.odd_iff.mp ox) pp)
  · decide +kernel

theorem floor103 {x : ℕ} (ox : Odd x) (sz : 3≤x) (pp : IsPrimePow x) (d : 103∣x+1) :
    617≤x := by
  apply table (c:=103) (t:=6) sz (by decide) d (S:=∅) (E:=∅) (D:=∅)
  · simpa [admissible] using And.intro sz (And.intro (Nat.odd_iff.mp ox) pp)
  · decide +kernel

theorem floor7 {n x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ¬Collision n)
    (m3 : 3∈ordinary n) (m5 : 5∈ordinary n) (m7 : 7∈ordinary n)
    (n13 : 13∉ordinary n) (no5 : ∀y∈ordinary n,¬5∣y+1)
    (hx : x∈ordinary n) (d : 7∣x+1) : 167≤x := by
  have only3 (y) (hy:y∈ordinary n) (dy:3∣y+1) := (rule hn s).2.2 3 m3 y hy 5 m5 dy (by decide)
  have n11 : 11∉ordinary n := fun hm => (by decide : 11≠5) (only3 11 hm (by decide))
  apply table (c:=7) (t:=24) ((rule hn s).1 _ hx).2.1 (by decide) d
    (S:={3,5,7}) (E:={11,13}) (D:={(3,5),(5,0)})
  · apply checked hn s hx
    · intro p hp; simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> exact ⟨by decide,by assumption⟩
    · intro p hp; simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl <;> exact ⟨by decide,by decide,by assumption⟩
    · intro u hu; simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact only3 _ hx
      · exact fun dv => (no5 _ hx dv).elim
  · decide +kernel

theorem floor13 {n x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ¬Collision n)
    (m3 : 3∈ordinary n) (m5 : 5∈ordinary n) (m7 : 7∈ordinary n) (m13 : 13∈ordinary n)
    (n103 : 103∉ordinary n) (no5 : ∀y∈ordinary n,¬5∣y+1)
    (hx : x∈ordinary n) (d : 13∣x+1) : 831≤x := by
  have only3 (y) (hy:y∈ordinary n) (dy:3∣y+1) := (rule hn s).2.2 3 m3 y hy 5 m5 dy (by decide)
  have only7 (y) (hy:y∈ordinary n) (dy:7∣y+1) := (rule hn s).2.2 7 m7 y hy 13 m13 dy (by decide)
  have n31 := over31 hn m3 m5 m7 m13
  have n3 (p) (neq:p≠5) (dv:3∣p+1) : p∉ordinary n := fun hm => neq (only3 p hm dv)
  have n11 := n3 11 (by decide) (by decide)
  have n17 := n3 17 (by decide) (by decide)
  have n23 := n3 23 (by decide) (by decide)
  have n29 := n3 29 (by decide) (by decide)
  have n19 : 19∉ordinary n := fun hm => no5 _ hm (by decide)
  apply table (c:=13) (t:=64) ((rule hn s).1 _ hx).2.1 (by decide) d
    (S:={3,5,7,13}) (E:={11,17,19,23,29,31,103}) (D:={(3,5),(5,0),(7,13)})
  · apply checked hn s hx
    · intro p hp; simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> exact ⟨by decide,by assumption⟩
    · intro p hp; simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by decide,by assumption⟩
    · intro u hu; simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl
      · exact only3 _ hx
      · exact fun dv => (no5 _ hx dv).elim
      · exact only7 _ hx
  · decide +kernel

end SquareSourcePred

namespace SquareSourceEven
open Finset SquareSourceActual SquareSourceSmall SquareSourceSupply SquareSourcePred
open SquareSourceWeights SquareSourceForest
open SquareGrahamBase (B_anti)

private theorem wt_bound {V : ℕ→ℚ} {x t : ℕ} (two : 2≤t) (floor : t≤x) :
    wt V x≤W t := (min_le_left _ _).trans (B_anti two floor)

private theorem free {n x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ¬Collision n)
    (hx : x∈ordinary n) (V : ℕ→ℚ) : wt V x≤2 :=
  (wt_bound (by decide : 2≤3) ((rule hn s).1 _ hx).2.1).trans_eq (by norm_num [W])

private theorem reject {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ¬Collision n)
    (large : 10≤n.factorization 2) (V : ℕ→ℚ) (one : ∀x∈ordinary n,1≤V x)
    (step : ∀x∈ordinary n,∀c∈ordinary n,c∣x+1 → wt V x≤V c)
    (u v w z : ℚ) (lo : 1≤u ∧ 1≤v ∧ 1≤w ∧ 1≤z)
    (h3 : 3∈ordinary n → wt V 3≤u) (h7 : 7∈ordinary n → wt V 7≤v)
    (h31 : 31∈ordinary n → wt V 31≤w) (h127 : 127∈ordinary n → wt V 127≤z)
    (gap : 1025/1024*(u*v*w*z)*(3071/3070)< (2:ℚ)) : False := by
  let M (x : ℕ) : ℚ := if x=3 then u else if x=7 then v else if x=31 then w else z
  have m1 (x) (h:x∈endpoints) : 1≤M x := by
    simp only [endpoints,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num [M] <;> tauto
  have paid (x) (hx:x∈ordinary n) (h:x∈endpoints) : wt V x≤M x := by
    simp only [endpoints,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · simpa [M] using h3 hx
    · simpa [M] using h7 hx
    · simpa [M] using h31 hx
    · simpa [M] using h127 hx
  obtain ⟨ord,child,uniq⟩ := rule hn s
  have est := estimate ord child uniq V one step M m1 paid
  have mprod : (∏x∈endpoints,M x)=u*v*w*z := by simp [endpoints,M]; ring
  rw [mprod] at est
  have pow : (1024:ℚ)≤2^n.factorization 2 := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) large : 1024≤2^n.factorization 2)
  have top : 1+1/((2:ℚ)^n.factorization 2) ≤ 1025/1024 := by
    rw [add_comm,←le_sub_iff_add_le,div_le_iff₀ (by positivity)]; linarith
  have combined := mul_le_mul top est (prod_nonneg (fun x _=>zero_le_one.trans (oneF x))) (by norm_num)
  have bal := ratio hn
  change (1+1/((2:ℚ)^n.factorization 2))*(∏x∈ordinary n,F x)=2 at bal
  linarith

theorem five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ¬Collision n)
    (evenA : Even (n.factorization 2)) (large : 10≤n.factorization 2) :
    5∈ordinary n ∧ ∀x∈ordinary n,¬5∣x+1 := by
  obtain ⟨c,cm,caseC,d3,bare⟩ := root hn s evenA large
  rcases caseC with rfl|big
  · exact ⟨cm,bare⟩
  have m3 := three_component hn s (by omega)
  have nc : c≠3 := by omega
  let V (x : ℕ) : ℚ := if x=c then 1 else if x=3 then F c else 2
  exfalso
  apply reject hn s large V
    (u:=F 3*F 29) (v:=W 7) (w:=W 31) (z:=W 127)
  · intro x _; dsimp [V]; split <;> try norm_num
    split <;> first | exact oneF c | norm_num
  · intro x hx y hy dy
    by_cases yc : y=c
    · subst y; exact (bare x hx dy).elim
    by_cases y3 : y=3
    · subst y
      have eq := (rule hn s).2.2 3 m3 x hx c cm dy d3
      subst x
      simp [V,wt,nc.symm]
    · simpa [V,yc,y3] using free hn s hx V
  · norm_num [F,W]
  · intro _
    have anti : F c≤F 29 := by
      unfold F
      gcongr
    exact (min_le_right (W 3) (F 3*V 3)).trans
      (by simpa [V,nc.symm] using mul_le_mul_of_nonneg_left anti (zero_le_one.trans (oneF 3)))
  · intro _; exact min_le_left _ _
  · intro _; exact min_le_left _ _
  · intro _; exact min_le_left _ _
  · norm_num [F,W]

private theorem seven_of_thirteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (s : ¬Collision n) (m13 : 13∈ordinary n) : 7∈ordinary n := by
  obtain ⟨m,c⟩ := component (by decide : Nat.Prime 13) m13
  obtain ⟨m7,c7⟩ := force (p:=7) hn s m c (by decide) (by decide) (by decide) (by decide)
  exact mem_image.mpr ⟨7,mem_erase.mpr ⟨by decide,m7⟩,c7⟩

private theorem without_thirteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ¬Collision n)
    (large : 10≤n.factorization 2) (m3 : 3∈ordinary n) (m5 : 5∈ordinary n)
    (no5 : ∀x∈ordinary n,¬5∣x+1) (n13 : 13∉ordinary n) : False := by
  let V (x : ℕ) : ℚ := if x=3 then F 5 else if x=5 then 1 else if x=7 then W 167 else if x=127 then W 507 else 2
  apply reject hn s large V (u:=F 3*F 5) (v:=F 7*(W 167)) (w:=W 31) (z:=F 127*W 507)
  · intro x _; dsimp only [V]; split_ifs <;> norm_num [W,F]
  · intro x hx y hy dy
    by_cases h3 : y=3
    · subst y
      have eq := (rule hn s).2.2 3 hy x hx 5 m5 dy (by decide)
      subst x
      simp [V,wt]
    by_cases h5 : y=5
    · subst y
      exact (no5 x hx dy).elim
    by_cases h7 : y=7
    · subst y
      have floor := floor7 hn s m3 m5 hy n13 no5 hx dy
      simpa [V] using (wt_bound (V:=V) (by decide : 2≤167) floor)
    by_cases h127 : y=127
    · subst y
      have floor := floor127 ((rule hn s).1 _ hx).1 ((rule hn s).1 _ hx).2.1 ((rule hn s).1 _ hx).2.2 dy
      simpa [V] using (wt_bound (V:=V) (by decide : 2≤507) floor)
    simpa [V,h3,h5,h7,h127] using free hn s hx V
  · norm_num [W,F]
  · intro _; simp [V,wt]
  · intro _; simp [V,wt]
  · intro _; exact min_le_left _ _
  · intro _; simp [V,wt]
  · norm_num [W,F]

private theorem without_103 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ¬Collision n)
    (large : 10≤n.factorization 2) (m3 : 3∈ordinary n) (m5 : 5∈ordinary n)
    (no5 : ∀x∈ordinary n,¬5∣x+1) (m13 : 13∈ordinary n)
    (n103 : 103∉ordinary n) : False := by
  have m7 := seven_of_thirteen hn s m13
  have n31 := over31 hn m3 m5 m7 m13
  let V (x : ℕ) : ℚ := if x=3 then F 5 else if x=5 then 1 else if x=7 then F 13*W 831 else if x=13 then W 831 else if x=127 then W 507 else 2
  apply reject hn s large V (u:=F 3*F 5) (v:=F 7*(F 13*W 831)) (w:=1) (z:=F 127*W 507)
  · intro x _; dsimp only [V]; split_ifs <;> norm_num [W,F]
  · intro x hx y hy dy
    by_cases h3 : y=3
    · subst y
      have eq := (rule hn s).2.2 3 hy x hx 5 m5 dy (by decide)
      subst x
      simp [V,wt]
    by_cases h5 : y=5
    · subst y
      exact (no5 x hx dy).elim
    by_cases h7 : y=7
    · subst y
      have eq := (rule hn s).2.2 7 hy x hx 13 m13 dy (by decide)
      subst x
      simp [V,wt]
    by_cases h13 : y=13
    · subst y
      have floor := floor13 hn s m3 m5 m7 m13 n103 no5 hx dy
      simpa [V] using (wt_bound (V:=V) (by decide : 2≤831) floor)
    by_cases h127 : y=127
    · subst y
      have floor := floor127 ((rule hn s).1 _ hx).1 ((rule hn s).1 _ hx).2.1 ((rule hn s).1 _ hx).2.2 dy
      simpa [V] using (wt_bound (V:=V) (by decide : 2≤507) floor)
    simpa [V,h3,h5,h7,h13,h127] using free hn s hx V
  · norm_num [W,F]
  · intro _; simp [V,wt]
  · intro _; simp [V,wt]
  · intro h; exact (n31 h).elim
  · intro _; simp [V,wt]
  · norm_num [W,F]

private theorem with_103 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ¬Collision n)
    (large : 10≤n.factorization 2) (m3 : 3∈ordinary n) (m5 : 5∈ordinary n)
    (no5 : ∀x∈ordinary n,¬5∣x+1) (m13 : 13∈ordinary n)
    (m103 : 103∈ordinary n) : False := by
  have m7 := seven_of_thirteen hn s m13
  have n31 := over31 hn m3 m5 m7 m13
  have n127 := over127 hn m3 m5 m7 m13 m103
  let V (x : ℕ) : ℚ := if x=3 then F 5 else if x=5 then 1 else if x=7 then F 13*(F 103*W 617) else if x=13 then F 103*W 617 else if x=103 then W 617 else 2
  apply reject hn s large V (u:=F 3*F 5) (v:=F 7*(F 13*(F 103*W 617))) (w:=1) (z:=1)
  · intro x _; dsimp only [V]; split_ifs <;> norm_num [W,F]
  · intro x hx y hy dy
    by_cases h3 : y=3
    · subst y
      have eq := (rule hn s).2.2 3 hy x hx 5 m5 dy (by decide)
      subst x
      simp [V,wt]
    by_cases h5 : y=5
    · subst y
      exact (no5 x hx dy).elim
    by_cases h7 : y=7
    · subst y
      have eq := (rule hn s).2.2 7 hy x hx 13 m13 dy (by decide)
      subst x
      simp [V,wt]
    by_cases h13 : y=13
    · subst y
      have eq := (rule hn s).2.2 13 hy x hx 103 m103 dy (by decide)
      subst x
      simp [V,wt]
    by_cases h103 : y=103
    · subst y
      have floor := floor103 ((rule hn s).1 _ hx).1 ((rule hn s).1 _ hx).2.1 ((rule hn s).1 _ hx).2.2 dy
      simpa [V] using (wt_bound (V:=V) (by decide : 2≤617) floor)
    simpa [V,h3,h5,h7,h13,h103] using free hn s hx V
  · norm_num [W,F]
  · intro _; simp [V,wt]
  · intro _; simp [V,wt]
  · intro h; exact (n31 h).elim
  · intro h; exact (n127 h).elim
  · norm_num [W,F]

theorem even_collision {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (evenA : Even (n.factorization 2)) (large : 10≤n.factorization 2) : Collision n := by
  by_contra s
  have m3 := three_component hn s (by omega)
  obtain ⟨m5,no5⟩ := five hn s evenA large
  by_cases m13 : 13∈ordinary n
  · by_cases m103 : 103∈ordinary n
    · exact with_103 hn s large m3 m5 no5 m13 m103
    · exact without_103 hn s large m3 m5 no5 m13 m103
  · exact without_thirteen hn s large m3 m5 no5 m13

theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : ¬Collision n) :
    n=6 ∨ n=60 ∨ n=87360 := by
  by_cases low : n.factorization 2<10
  · exact small hn s low
  by_cases odd : Odd (n.factorization 2)
  · exact (s (odd_collision hn odd (by omega))).elim
  · exact (s (even_collision hn (Nat.not_odd_iff_even.mp odd) (by omega))).elim

end SquareSourceEven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4.H2 := by
  intro n hn
  dsimp only
  intro unique
  apply SquareSourceEven.classify hn
  rintro ⟨r,hr,nr,q,hq,t,ht,neq,dq,dt⟩
  exact unique r (Finset.mem_erase.mpr ⟨nr,hr⟩) ⟨q,hq,t,ht,neq,dq,dt⟩
