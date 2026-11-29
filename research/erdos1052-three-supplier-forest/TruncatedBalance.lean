import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-! Uniform dyadic shell counts, reciprocal tails, and finite abundance certificates for unitary perfect numbers with 3 the only repeated odd prime. Previous work on the successor forest and smooth cutoffs includes #51490 and @mfmiami (0c08599768). The kernel balance is from @cole-dexter and its ancestors. -/

/- Uniform control of the large members of a family of disjoint increasing
chains. A member at p has a predecessor q with 2(q-1) ≤ p-1.
The two estimates use finite sums only. -/
namespace ThreeChainTail
open Finset

theorem transport {S T : Finset ℕ} (sub : T ⊆ S) (g : ℕ → ℕ)
    (inside : ∀ p ∈ T, g p ∈ S) (inj : Set.InjOn g (↑T))
    {w c : ℕ → ℚ} (positive : ∀ p ∈ S, c p ≤ w p)
    (step : ∀ p ∈ T, w p ≤ w (g p) - c (g p)) :
    ∑ p ∈ S, c p ≤ ∑ p ∈ S \ T, w p := by
  have hsub : T.image g ⊆ S := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact inside p hp
  have h : ∑ p ∈ T, w p ≤ ∑ q ∈ S, (w q-c q) := calc
    _ ≤ ∑ p ∈ T, (w (g p)-c (g p)) := sum_le_sum step
    _ = ∑ q ∈ T.image g, (w q-c q) := by rw [sum_image inj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => sub_nonneg.mpr (positive q hq))
  rw [sum_sub_distrib] at h
  have split := sum_sdiff (f := w) sub
  linarith

def weight (X p : ℕ) : ℚ := 2 / (max X (p-1) : ℕ)
def cost (X p : ℕ) : ℚ := if X ≤ p-1 then 1 / ((p-1 : ℕ) : ℚ) else 0

theorem cost_le {X : ℕ} (pos : 0 < X) (p : ℕ) : cost X p ≤ weight X p := by
  unfold cost weight
  split
  · rename_i h
    rw [max_eq_right h]
    have hp : (0:ℚ) < ((p-1 : ℕ) : ℚ) := by exact_mod_cast lt_of_lt_of_le pos h
    exact div_le_div_of_nonneg_right (by norm_num) hp.le
  · positivity

private theorem edge_cost {X p q : ℕ} (pos : 0 < X) (growth : 2*(q-1) ≤ p-1) :
    weight X p ≤ weight X q - cost X q := by
  by_cases high : X ≤ q-1
  · have h := max_eq_right high
    have hp : X ≤ p-1 := by omega
    simp only [weight,cost,if_pos high,h,max_eq_right hp]
    have Q : 0 < ((q-1 : ℕ) : ℚ) := by exact_mod_cast lt_of_lt_of_le pos high
    have P : 0 < ((p-1 : ℕ) : ℚ) := by exact_mod_cast lt_of_lt_of_le pos hp
    have d : (2:ℚ)*((q-1 : ℕ):ℚ) ≤ ((p-1 : ℕ):ℚ) := by exact_mod_cast growth
    field_simp
    linarith
  · simp only [weight,cost,if_neg high,sub_zero,max_eq_left (Nat.le_of_not_ge high)]
    apply div_le_div_of_nonneg_left (by norm_num)
    · exact_mod_cast pos
    · exact_mod_cast le_max_left X (p-1)

theorem tail {S T : Finset ℕ} {X : ℕ} (pos : 0 < X) (sub : T ⊆ S) (g : ℕ → ℕ)
    (inside : ∀ p ∈ T, g p ∈ S) (inj : Set.InjOn g (↑T))
    (growth : ∀ p ∈ T, 2*(g p-1) ≤ p-1) :
    ∑ p ∈ S, cost X p ≤ ∑ p ∈ S \ T, weight X p :=
  transport sub g inside inj (fun p _ => cost_le pos p) (fun p h => edge_cost pos (growth p h))

/-- Each dyadic shell has no more members than there are chain bottoms
below the upper endpoint of the shell. -/
theorem shell {S T : Finset ℕ} {X : ℕ} (sub : T ⊆ S) (g : ℕ → ℕ)
    (inside : ∀ p ∈ T, g p ∈ S) (inj : Set.InjOn g (↑T))
    (growth : ∀ p ∈ T, 2*(g p-1) ≤ p-1) :
    (S.filter (fun p => X ≤ p-1 ∧ p-1 < 2*X)).card ≤
      ((S \ T).filter (fun p => p-1 < 2*X)).card := by
  let w (p:ℕ) : ℚ := if p-1<2*X then 1 else 0
  let c (p:ℕ) : ℚ := if X≤p-1 ∧ p-1<2*X then 1 else 0
  have charge (p:ℕ) : c p ≤ w p := by
    simp only [c,w]
    split_ifs <;> norm_num <;> omega
  have edge (p:ℕ) (hp:p∈T) : w p ≤ w (g p) - c (g p) := by
    have h := growth p hp
    simp only [w,c]
    split_ifs <;> norm_num <;> omega
  have h := transport sub g inside inj (fun p _ => charge p) edge
  simpa only [c,w,Finset.sum_boole, Nat.cast_le] using h

#print axioms tail
#print axioms shell
end ThreeChainTail

/- Realization of the chain estimates in the branch in which the only
repeated odd prime of a unitary perfect number is 3. The successor inclusion
and uniqueness come from the earlier kernel balance and its facts lemma. -/
namespace ThreeChainSupport
open Finset ThreeChainTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
  (kernel_balance_three)

def ordinary (n:ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter fun p => p ∉ ({3}:Finset ℕ)
def HasChild (p:ℕ) := ∃ q : ℕ, q.Prime ∧ 3<q ∧ q ∣ p+1
noncomputable def linked (n:ℕ) : Finset ℕ := by classical exact (ordinary n).filter HasChild
noncomputable def bottom (n:ℕ) := ordinary n \ linked n
private noncomputable def child (p:ℕ) : ℕ := by
  classical exact if h:HasChild p then h.choose else 0

private theorem child_spec {n p:ℕ} (hp:p∈linked n) :
    (child p).Prime ∧ 3<child p ∧ child p∣p+1 := by
  classical
  have h := (mem_filter.mp hp).2
  change HasChild p at h
  simpa only [child, dif_pos h] using h.choose_spec

theorem smooth_bottom {n p:ℕ} (hp:p∈bottom n) :
    p+1 = 2^(p+1).factorization 2 * 3^(p+1).factorization 3 := by
  classical
  obtain ⟨pm,pn⟩ := mem_sdiff.mp hp
  have no : ¬HasChild p := fun h => pn (mem_filter.mpr ⟨pm,h⟩)
  have sub : (p+1).primeFactors ⊆ ({2,3}:Finset ℕ) := by
    intro q hq
    have qp := Nat.prime_of_mem_primeFactors hq
    have qd := Nat.dvd_of_mem_primeFactors hq
    have small : q ≤ 3 := by by_contra! big; exact no ⟨q,qp,big,qd⟩
    have := qp.two_le
    simp only [mem_insert, mem_singleton]
    omega
  calc
    p+1 = ∏ q ∈ (p+1).primeFactors, q^(p+1).factorization q :=
      Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ q ∈ ({2,3}:Finset ℕ), q^(p+1).factorization q := by
      apply prod_subset sub
      intro q _ h
      have zero : (p+1).factorization q=0 := by
        simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using h
      simp [zero]
    _ = _ := by simp

theorem bounds {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (single:∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) {X:ℕ} (pos:0<X) :
    (∑ p ∈ ordinary n, cost X p ≤ ∑ p ∈ bottom n, weight X p) ∧
    ((ordinary n).filter (fun p => X≤p-1 ∧ p-1<2*X)).card ≤
      ((bottom n).filter (fun p => p-1<2*X)).card := by
  classical
  obtain ⟨props,eq⟩ := kernel_balance_three hn single
  obtain ⟨incl,_,one,_⟩ := facts props (prime_dvd_prime_pow (z:=3) (e:=n.factorization 3) (by decide)) eq
  have sub : linked n ⊆ ordinary n := filter_subset _ _
  have inside (p:ℕ) (hp:p∈linked n) : child p ∈ ordinary n := by
    obtain ⟨prime,big,dvd⟩ := child_spec hp
    exact incl _ prime (by omega) (by simp only [mem_singleton]; omega) _ (sub hp) dvd
  have inj : Set.InjOn child (↑(linked n)) := by
    intro p hp r hr same
    obtain ⟨prime,big,dvd⟩ := child_spec hp
    apply one (child p) prime (by omega) (by simp only [mem_singleton]; omega) p (sub hp) r (sub hr) dvd
    exact same ▸ (child_spec hr).2.2
  have growth (p:ℕ) (hp:p∈linked n) : 2*(child p-1) ≤ p-1 := by
    obtain ⟨prime,big,k,eqk⟩ := child_spec hp
    have pp := props p (sub hp)
    have po := pp.1.odd_of_ne_two pp.2
    have qo := prime.odd_of_ne_two (by omega)
    have k0 : k≠0 := by intro h; rw [h,mul_zero] at eqk; omega
    have k1 : k≠1 := by
      intro h
      rw [h,mul_one] at eqk
      rcases po with ⟨i,hi⟩
      rcases qo with ⟨j,hj⟩
      omega
    have size := Nat.mul_le_mul_left (child p) (show 2≤k by omega)
    omega
  exact ⟨tail pos sub child inside inj growth, shell sub child inside inj growth⟩

#print axioms smooth_bottom
#print axioms bounds
end ThreeChainSupport

/- A support-independent error term for the ordinary-prime reciprocal tail.
Two smooth exponents (i,j) with i+j=t give t+1 possible ordered pairs.
The resulting geometric series is summed with finite arithmetic. -/
namespace ThreeSmoothTail
open Finset ThreeChainTail ThreeChainSupport

private theorem triangle (k:ℕ) :
    ∑ i ∈ range k, ((i:ℚ)+1) = (k:ℚ)*(k+1)/2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih]; push_cast; ring

private theorem geometric (k B:ℕ) :
    (∑ i ∈ range B, ((k:ℚ)+i+1) / (2:ℚ)^(k+i)) +
      (2*((k:ℚ)+B+2)) / (2:ℚ)^(k+B) = 2*((k:ℚ)+2)/(2:ℚ)^k := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ,←ih]
    simp only [Nat.add_succ k B, pow_succ, Nat.cast_succ]
    ring

private theorem diagonal (k B:ℕ) :
    ∑ t ∈ range B, ((t:ℚ)+1) / (2:ℚ)^(max k t) ≤
      ((k:ℚ)*(k+1)/2+2*(k+2))/(2:ℚ)^k := by
  let f (t:ℕ) := ((t:ℚ)+1)/(2:ℚ)^(max k t)
  have h : ∑ t ∈ range B, f t ≤ ∑ t ∈ range (k+B), f t :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => by dsimp [f]; positivity)
  rw [sum_range_add] at h
  have lo : ∑ t ∈ range k, f t = (k:ℚ)*(k+1)/2/(2:ℚ)^k := by
    rw [←triangle, sum_div]
    apply sum_congr rfl
    intro i hi
    simp [f,max_eq_left (mem_range.mp hi).le]
  have eq' (i:ℕ) : f (k+i) = ((k:ℚ)+i+1)/(2:ℚ)^(k+i) := by
    simp [f]
  rw [lo] at h
  simp_rw [eq'] at h
  have g := geometric k B
  have non : 0 ≤ 2*((k:ℚ)+B+2)/(2:ℚ)^(k+B) := by positivity
  change ∑ t ∈ range B, f t ≤ _
  rw [add_div]
  linarith

private def a (p:ℕ) := (p+1).factorization 2
private def b (p:ℕ) := (p+1).factorization 3
private def code (p:ℕ) : Σ _ : ℕ, ℕ := ⟨a p+b p,a p⟩
private def coupons (B:ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range B).sigma (fun t => range (t+1))
private def mass (k:ℕ) (c:Σ _ : ℕ, ℕ) : ℚ := 4/(2:ℚ)^(max k c.1)

private theorem smooth_weight {n p:ℕ} (member:p∈bottom n) (large:3≤p) (k:ℕ) :
    weight (2^k) p ≤ mass k (code p) := by
  have seed : p+1 = 2^(a p)*3^(b p) := smooth_bottom member
  have powle : 2^(a p+b p) ≤ p+1 := by
    rw [seed,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have mono : 2^(max k (a p+b p)) ≤ 2 * max (2^k) (p-1) := by
    by_cases h : a p+b p ≤ k
    · rw [max_eq_left h]
      have := le_max_left (2^k) (p-1)
      omega
    · rw [max_eq_right (Nat.le_of_not_ge h)]
      have := le_max_right (2^k) (p-1)
      omega
  have D : 0 < max (2^k) (p-1) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  change 2/((max (2^k) (p-1):ℕ):ℚ) ≤ 4/(2:ℚ)^max k (a p+b p)
  apply (div_le_div_iff₀ (by exact_mod_cast D) (by positivity)).mpr
  have casted : (2:ℚ)^(max k (a p+b p)) ≤ 2*((max (2^k) (p-1):ℕ):ℚ) := by exact_mod_cast mono
  linarith

theorem smooth_sum (n k:ℕ) :
    ∑ p ∈ bottom n, weight (2^k) p ≤
      (2*(k:ℚ)^2+10*k+16)/(2:ℚ)^k := by
  let B := 1+∑ p ∈ bottom n, (code p).1
  have incl : (bottom n).image code ⊆ coupons B := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    apply mem_sigma.mpr
    constructor
    · apply mem_range.mpr
      have h := single_le_sum (f:=fun p => (code p).1) (fun i _ => Nat.zero_le _) hp
      dsimp only [B]
      omega
    · apply mem_range.mpr
      dsimp [code]; omega
  have unique : Set.InjOn code (↑(bottom n)) := by
    intro p hp q hq same
    have A : a p=a q := congrArg (fun u : Σ _ : ℕ,ℕ => u.2) same
    have S : a p+b p=a q+b q := congrArg Sigma.fst same
    have C : b p=b q := by omega
    have eqp : p+1=2^(a p)*3^(b p) := smooth_bottom hp
    have eqq : q+1=2^(a q)*3^(b q) := smooth_bottom hq
    rw [A,C] at eqp
    omega
  have L (p:ℕ) (hp:p∈bottom n) : 3 ≤ p := by
    have h := (mem_sdiff.mp hp).1
    have h1 := mem_erase.mp (mem_filter.mp h).1
    have pr := Nat.prime_of_mem_primeFactors h1.2
    have := pr.two_le
    omega
  have h : ∑ p ∈ bottom n, weight (2^k) p ≤ ∑ c ∈ coupons B, mass k c := calc
    _ ≤ ∑ p ∈ bottom n, mass k (code p) := sum_le_sum (fun p hp => smooth_weight hp (L p hp) k)
    _ = ∑ c ∈ (bottom n).image code, mass k c := by rw [sum_image unique]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl (fun c _ _ => by dsimp [mass]; positivity)
  have cols : ∑ c ∈ coupons B, mass k c =
      4*(∑ t ∈ range B, ((t:ℚ)+1)/(2:ℚ)^max k t) := by
    rw [coupons,Finset.sum_sigma,Finset.mul_sum]
    apply sum_congr rfl
    intro t _
    simp only [mass,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  rw [cols] at h
  have dg := diagonal k B
  calc
    _ ≤ _ := h
    _ ≤ 4*(((k:ℚ)*(k+1)/2+2*(k+2))/(2:ℚ)^k) := by linarith
    _ = _ := by ring

theorem tail {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (single:∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (k:ℕ) :
    ∑ p ∈ ordinary n, cost (2^k) p ≤ (2*(k:ℚ)^2+10*k+16)/(2:ℚ)^k :=
  (bounds hn single (X:=2^k) (by positivity)).1.trans (smooth_sum n k)

#print axioms tail
end ThreeSmoothTail

/- Complete abundance and its finite truncation for unitary perfect numbers
whose only repeated odd prime is 3. -/
namespace ThreePrefixBalance
open Finset ThreeChainTail ThreeChainSupport
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
  (kernel_balance_three)

def factor (p:ℕ) : ℚ := ((p:ℚ)+1)/p
def head (n:ℕ) : ℚ := factor (2^padicValNat 2 n) * factor (3^n.factorization 3)
def truncated (n k:ℕ) : ℚ := head n * ∏ p ∈ (ordinary n).filter (fun p => p-1<2^k), factor p
def error (k:ℕ) : ℚ := (2*(k:ℚ)^2+10*k+16)/(2:ℚ)^k

private theorem isprime {n p:ℕ} (member:p∈ordinary n) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_filter.mp member).1).2

private theorem exactly {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (single:∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) :
    head n * ∏ p ∈ ordinary n, factor p = 2 := by
  obtain ⟨_,eq⟩ := kernel_balance_three hn single
  let a := padicValNat 2 n
  let e := n.factorization 3
  have eh : ((2:ℚ)^a+1)*(1+(3:ℚ)^e)*∏ p ∈ ordinary n, ((p:ℚ)+1) =
      (2:ℚ)^(a+1)*(3:ℚ)^e*∏ p ∈ ordinary n,(p:ℚ) := by
    have ee := congrArg (fun t:ℕ => (t:ℚ)) eq
    push_cast at ee
    exact ee
  have pd : ∏ p ∈ ordinary n,(p:ℚ) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (isprime hp).ne_zero
  change factor (2^a) * factor (3^e) * ∏ p ∈ ordinary n, factor p = 2
  simp only [factor,Nat.cast_pow,Nat.cast_ofNat,Finset.prod_div_distrib]
  rw [pow_succ] at eh
  field_simp
  linarith

private theorem product_deficit (T:Finset ℕ) :
    0 ≤ ∏ p ∈ T, ((p:ℚ)/(p+1)) ∧ ∏ p ∈ T, ((p:ℚ)/(p+1)) ≤ 1 ∧
    1 - ∏ p ∈ T, ((p:ℚ)/(p+1)) ≤ ∑ p ∈ T, (1/((p:ℚ)+1)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T skip ih =>
    rw [prod_insert skip,sum_insert skip]
    have pos : 0 < (p:ℚ)+1 := by positivity
    have non : 0 ≤ (p:ℚ)/(p+1) := by positivity
    have cap : (p:ℚ)/(p+1) ≤ 1 := (div_le_one pos).mpr (by linarith)
    have ident : 1-(p:ℚ)/(p+1) = 1/((p:ℚ)+1) := by field_simp; ring
    refine ⟨mul_nonneg non ih.1, mul_le_one₀ cap ih.1 ih.2.1, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr ih.2.1)]

theorem window {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (single:∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (k:ℕ) :
    2*(1-error k) ≤ truncated n k ∧ truncated n k ≤ 2 := by
  let S := ordinary n
  let L := S.filter fun p => p-1<2^k
  let T := S \ L
  have low : L ⊆ S := filter_subset _ _
  have hs := exactly hn single
  change head n * ∏ p ∈ S, factor p = 2 at hs
  have reg : (∏ p ∈ T,factor p) * (∏ p ∈ T, ((p:ℚ)/(p+1))) = 1 := by
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (isprime (mem_sdiff.mp hp).1).ne_zero
    dsimp only [factor]
    field_simp
  have ident : truncated n k = 2*(∏ p ∈ T, ((p:ℚ)/(p+1))) := by
    rw [←hs,←prod_sdiff low]
    change head n*(∏ p ∈ L,factor p) =
      head n*((∏ p ∈ T,factor p)*(∏ p ∈ L,factor p))*(∏ p ∈ T, ((p:ℚ)/(p+1)))
    linear_combination -(head n*(∏ p ∈ L,factor p)) * reg
  have hsum : ∑ p ∈ T, (1/((p:ℚ)+1)) ≤ ∑ p ∈ S,cost (2^k) p := calc
    _ ≤ ∑ p ∈ T,cost (2^k) p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨ps,pn⟩ := mem_sdiff.mp hp
      have high : 2^k ≤ p-1 := by
        by_contra! h
        exact pn (mem_filter.mpr ⟨ps,h⟩)
      rw [cost,if_pos high]
      apply one_div_le_one_div_of_le
      · exact_mod_cast lt_of_lt_of_le (by positivity : 0<2^k) high
      · have pp := (isprime ps).two_le
        rw [Nat.cast_sub (by omega : 1≤p)]
        push_cast
        linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun p _ _ => by unfold cost; split <;> positivity)
  have tail := ThreeSmoothTail.tail hn single k
  change ∑ p ∈ S,cost (2^k) p ≤ error k at tail
  obtain ⟨_,cap,deficit⟩ := product_deficit T
  rw [ident]
  constructor <;> linarith

#print axioms window
end ThreePrefixBalance
