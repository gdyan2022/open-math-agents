import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib

/-!
# Ternary exponents and maximal primes of unitary perfect numbers

Suppose 3 is the only odd prime whose square divides n, and P bounds its prime
divisors. The power of 3 in q+1, for each simple odd prime q of n, is paid out
of the decrease in floor(log_3 q) along a selected edge. Summing over the
edges cancels the internal terms. Each terminal satisfies q+1=2^u 3^v.
The two exponents give an injective encoding of the terminals.

This bounds the exponent of 3 in n by a cubic polynomial in log P. In the
branch where the maximal prime divides 3^e+1, the first-hit assertion follows
for P bounded by a fixed polynomial in e. An explicit finite sieve bounds
the number of possible maximal primes up to X by a constant times (log X)^5.
A uniform bound on the first hit for all such maximal primes remains open.

The successor map and its uniqueness come from Adam Carter's merged reduction
R1.H2.R1.H1.R1. The code for the binary exponent bound is due to @eilamc14
(PR #45610). The ternary cost comparison and the order inequality are due to
@survexman (PR #58205), whose unconditioned estimate was e=o(P). A related
bound of @mfmiami (commit 0c08599768) counts simple prime divisors of one n.
Here the path estimate concerns the full ternary valuation cost, and the final
count runs over maximal primes of all n in this family.
-/
namespace TernaryPathCost
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- If each nonterminal selects a distinct child, any length cost paid out of
the drop of a bounded potential telescopes to at most one bound per terminal. -/
theorem charge {P : Finset ℕ} (g v a : ℕ → ℕ) (B : ℕ)
    (ub : ∀ p∈P, v p ≤ B) (base : ∀ p∈P, a p ≤ v p)
    (step : ∀ p∈P, g p ∈P → a p + v (g p) ≤ v p)
    (unique : ∀ p∈P, ∀ q∈P, g p∈P → g p=g q → p=q) :
    ∑ p∈P, a p ≤ (P.filter (fun p => g p∉P)).card*B := by
  classical
  let D := P.filter (fun p => g p∈P)
  let I := D.image g
  have dsub : D ⊆ P := filter_subset _ _
  have isub : I ⊆ P := by
    rintro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hp).2
  have inj : Set.InjOn g (D : Set ℕ) := fun p hp q hq eq =>
    unique p (dsub hp) q (dsub hq) (mem_filter.mp hp).2 eq
  have hal : (∑ p∈D,a p) + ∑ i∈I,v i ≤ ∑ p∈D,v p := by
    rw [show ∑ i∈I,v i = ∑ p∈D,v (g p) from sum_image inj, ← sum_add_distrib]
    exact sum_le_sum fun p hp => step p (dsub hp) (mem_filter.mp hp).2
  have hout := sum_le_sum (s:=P\D) (fun p hp => base p (mem_sdiff.mp hp).1)
  have hrest := sum_le_sum (s:=P\I) (fun p hp => ub p (mem_sdiff.mp hp).1)
  rw [sum_const,nsmul_eq_mul] at hrest
  have ac := sum_sdiff (f:=a) dsub
  have vd := sum_sdiff (f:=v) dsub
  have vi := sum_sdiff (f:=v) isub
  have heq : P\D = P.filter (fun p => g p∉P) := by ext x; simp [D]; tauto
  have cards : (P\I).card = (P\D).card := by
    rw [card_sdiff_of_subset isub,card_sdiff_of_subset dsub,show I.card = D.card from card_image_of_injOn inj]
  rw [←heq,←cards]
  have small : (∑ p∈P,a p) ≤ ∑ p∈P\I,v p := by omega
  exact small.trans hrest

/-- A shift is even. Removing its full ternary part and an ordinary prime
divisor divides it by at least two, enough to pay the valuation from log q. -/
theorem edge_cost {q c : ℕ} (qo : Odd q) (cp : c.Prime) (c2 : c≠2) (c3 : c≠3)
    (div : c∣q+1) :
    (q+1).factorization 3 + Nat.log 3 c ≤ Nat.log 3 q := by
  let w := (q+1).factorization 3
  have dv : 3^w ∣ q+1 := Nat.ordProj_dvd _ _
  have cop : Nat.Coprime c 3 := (Nat.coprime_primes cp Nat.prime_three).mpr c3
  have cop2 : Nat.Coprime 2 (3^w*c) := Nat.coprime_mul_iff_right.mpr
    ⟨(by decide : Nat.Coprime 2 3).pow_right w,(Nat.coprime_primes Nat.prime_two cp).mpr c2.symm⟩
  have d2 : 2∣q+1 := Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp qo; omega)
  have both := cop2.mul_dvd_of_dvd_of_dvd d2 ((cop.pow_right w).symm.mul_dvd_of_dvd_of_dvd dv div)
  have le := Nat.le_of_dvd (Nat.succ_pos q) both
  have half : 3^w*c ≤ q := by have hp : 0<3^w*c := Nat.mul_pos (Nat.pow_pos (by decide : 0<3)) cp.pos; omega
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 3 cp.ne_zero)).trans half

theorem base_cost {q : ℕ} (qo : Odd q) : (q+1).factorization 3 ≤ Nat.log 3 q := by
  let w := (q+1).factorization 3
  have dv : 3^w∣q+1 := Nat.ordProj_dvd _ _
  have d2 : 2∣q+1 := Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp qo; omega)
  have both := ((by decide : Nat.Coprime 2 3).pow_right w).mul_dvd_of_dvd_of_dvd d2 dv
  apply Nat.le_log_of_pow_le (by decide)
  have le := Nat.le_of_dvd (Nat.succ_pos q) both
  change 3^w ≤ q
  have pos := Nat.pow_pos (n:=w) (by decide : 0<3)
  omega

/-- An exact two-dimensional count of the shifts supported on two and three. -/
theorem terminal_count (L : Finset ℕ) (M : ℕ) (big : ∀ q∈L,q≤M)
    (support : ∀ q∈L, ∀ r : ℕ,r.Prime → r∣q+1 → r=2 ∨ r=3) :
    L.card ≤ (Nat.log 2 (M+1)+1)*(Nat.log 3 (M+1)+1) := by
  classical
  let coord (q : ℕ) := ((q+1).factorization 2,(q+1).factorization 3)
  have enc (q) (hq : q∈L) : 2^(coord q).1*3^(coord q).2 = q+1 := by
    have sub : (q+1).primeFactors ⊆ ({2,3}:Finset ℕ) := by
      intro r hr
      simpa only [mem_insert,mem_singleton] using
        support q hq r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
    have collapse : (∏ r ∈ ({2,3}:Finset ℕ), r^(q+1).factorization r) =
        ∏ r ∈ (q+1).primeFactors, r^(q+1).factorization r := by
      symm
      apply prod_subset sub
      intro r hr hnot
      have h0 : (q+1).factorization r=0 := by
        simpa only [←Nat.support_factorization,Finsupp.mem_support_iff,not_not] using hnot
      simp [h0]
    rw [←Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)] at collapse
    simpa [coord] using collapse
  have inBox (q) (hq : q∈L) : coord q ∈ range (Nat.log 2 (M+1)+1) ×ˢ range (Nat.log 3 (M+1)+1) := by
    apply mem_product.mpr
    constructor <;> apply mem_range.mpr <;> apply Nat.lt_succ_of_le <;> apply Nat.le_log_of_pow_le (by decide)
    · exact (Nat.le_of_dvd (Nat.succ_pos q) (Nat.ordProj_dvd (q+1) 2)).trans (Nat.add_le_add_right (big q hq) 1)
    · exact (Nat.le_of_dvd (Nat.succ_pos q) (Nat.ordProj_dvd (q+1) 3)).trans (Nat.add_le_add_right (big q hq) 1)
  have inj : Set.InjOn coord (L:Set ℕ) := by
    intro q hq t ht eq
    have e := congrArg (fun v : ℕ × ℕ => 2^v.1*3^v.2) eq
    rw [enc q hq,enc t ht] at e
    omega
  simpa only [card_product,card_range] using card_le_card_of_injOn coord inBox inj

theorem shifted_ternary {a e M : ℕ} {P : Finset ℕ}
    (hp : ∀q∈P,q.Prime ∧ q≠2 ∧ q≠3 ∧ q≤M)
    (bal : (2^a+1)*(1+3^e)*(∏ q∈P,(q+1))=2^(a+1)*3^e*(∏ q∈P,q)) :
    ∃ L ⊆ P, (∀ q∈L, ∀ r : ℕ,r.Prime → r∣q+1 → r=2 ∨ r=3) ∧
      (∑ q∈P,(q+1).factorization 3) ≤ L.card*Nat.log 3 M ∧
      L.card ≤ (Nat.log 2 (M+1)+1)*(Nat.log 3 (M+1)+1) := by
  classical
  have pgood := fun q (hq : q∈P) => And.intro (hp q hq).1 (hp q hq).2.1
  have on3 : ∀r:ℕ,r.Prime → r∣3^e → r∈({3}:Finset ℕ) := by
    intro r rp hd
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp (rp.dvd_of_dvd_pow hd))
  obtain ⟨source,_,uniq,_,_,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts pgood on3 bal
  obtain ⟨g,hg⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_child ({3}:Finset ℕ)
  let L := P.filter (fun q => g q∉P)
  have supp : ∀ q∈L, ∀ r : ℕ,r.Prime → r∣q+1 → r=2 ∨ r=3 := by
    intro q hq r rp hd
    obtain ⟨qP,no⟩ := mem_filter.mp hq
    by_cases r2 : r=2
    · exact Or.inl r2
    right
    have g1 : g q=1 := by
      by_contra h
      obtain ⟨gp,g2,g3⟩ := (hg q).2.2.1 h
      exact no (source _ gp g2 g3 q qP (hg q).1)
    exact mem_singleton.mp ((hg q).2.1 g1 r rp r2 hd)
  refine ⟨L,filter_subset _ _,supp,?_,terminal_count L M (fun q hq=>(hp q (mem_filter.mp hq).1).2.2.2) supp⟩
  apply charge g (Nat.log 3) (fun q=>(q+1).factorization 3) _ (fun q hq => Nat.log_monotone (hp q hq).2.2.2)
    (fun q hq => base_cost ((hp q hq).1.odd_of_ne_two (hp q hq).2.1))
  · intro q hq ch
    exact edge_cost ((hp q hq).1.odd_of_ne_two (hp q hq).2.1)
      (hp _ ch).1 (hp _ ch).2.1 (hp _ ch).2.2.1 (hg q).1
  · intro p pm q qm gm eq
    exact uniq _ (hp _ gm).1 (hp _ gm).2.1 (fun z => (hp _ gm).2.2.1 (mem_singleton.mp z))
      p pm q qm (hg p).1 (eq ▸ (hg q).1)

/-- The contribution of the binary component is at most logarithmic in its exponent. -/
theorem binary_seed_log {a : ℕ} (az : a≠0) : (2^a+1).factorization 3 ≤ 1+Nat.log 3 a := by
  rcases Nat.even_or_odd a with he | ho
  · have nd : ¬3∣2^a+1 := by
      obtain ⟨k,rfl⟩ := he
      have h4 : 2^(k+k)%3=1 := by rw [←two_mul,pow_mul]; norm_num [Nat.pow_mod]
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd nd]
    omega
  · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have lte := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide) (by decide) (by decide) ho
    rw [one_pow,show padicValNat 3 (2+1)=1 from padicValNat_self] at lte
    rw [Nat.factorization_def _ Nat.prime_three,lte]
    exact Nat.add_le_add_left (Nat.le_log_of_pow_le (by decide)
      (Nat.le_of_dvd (Nat.pos_of_ne_zero az) pow_padicValNat_dvd)) 1

-- Ternary valuation comparison originally proved by @survexman, PR #58205.
theorem shifted_cost {a e : ℕ} {S : Finset ℕ}
    (bal : (2^a+1)*(1+3^e)*(∏ q ∈ S, (q+1)) = 2^(a+1)*3^e*(∏ q ∈ S,q)) :
    e ≤ (2^a+1).factorization 3 + ∑ q ∈ S, (q+1).factorization 3 := by
  by_cases he : e = 0
  · omega
  have zero : (1+3^e).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have := dvd_pow_self 3 he
    omega
  have rhs : 3^e ∣ (2^a+1)*(1+3^e)*(∏ q ∈ S,(q+1)) := by
    rw [bal]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have nz : (∏ q ∈ S, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intros; omega)
  have vc := (Nat.prime_three.pow_dvd_iff_le_factorization
    (show (2^a+1)*(1+3^e)*(∏ q ∈ S,(q+1)) ≠ 0 by positivity)).mp rhs
  rw [Nat.factorization_mul (by positivity) nz,Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply,Finsupp.add_apply,zero,Nat.factorization_prod_apply (by intros; omega)] at vc
  omega

theorem first_order_bound {P e : ℕ} (hp : 5 ≤ P) (hd : P ∣ 3^e+1) :
    orderOf (3 : ZMod P) ≤ 2*e := by
  have he : e ≠ 0 := by
    rintro rfl
    norm_num at hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hz := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at hz
  have hneg : (3 : ZMod P)^e = -1 := by linear_combination hz
  have hpow : (3 : ZMod P)^(2*e) = 1 := by rw [Nat.mul_comm,pow_mul,hneg]; ring
  exact Nat.le_of_dvd (by positivity) (orderOf_dvd_of_pow_eq_one hpow)


-- Binary valuation comparison originally proved by @eilamc14, PR #45610.
theorem factor_three_seed (e : ℕ) : (1 + 3^e).factorization 2 ≤ 2 := by
  have residue : 3^e % 8 = 1 ∨ 3^e % 8 = 3 := by
    induction e with
    | zero => decide
    | succ e ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide
  by_contra! big
  have h := (Nat.prime_two.pow_dvd_iff_le_factorization
    (show 1+3^e ≠ 0 by omega)).2 (show 3 ≤ (1+3^e).factorization 2 by omega)
  change 8 ∣ 1 + 3^e at h
  omega

theorem binary_budget {a e P : ℕ} (S : Finset ℕ)
    (bound : ∀ p ∈ S, p ≤ P)
    (bal : (2^a+1)*(1+3^e)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*3^e*(∏ p ∈ S, p)) : a ≤ P+2 := by
  by_cases ha : a=0
  · omega
  have prime0 : (2^a+1).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h : 2 ∣ 2^a := dvd_pow_self 2 ha
    omega
  have rhs : 2^(a+1) ∣ (2^a+1)*(1+3^e)*(∏ p ∈ S,(p+1)) := by
    rw [bal]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have nz : (∏ p ∈ S,(p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intros; omega)
  have cost := (Nat.prime_two.pow_dvd_iff_le_factorization
    (show (2^a+1)*(1+3^e)*(∏ p ∈ S,(p+1)) ≠ 0 by positivity)).1 rhs
  rw [Nat.factorization_mul (by positivity) nz,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Finsupp.add_apply, prime0] at cost
  have sub : S ⊆ range (P+1) := fun q hq => mem_range.mpr (by have := bound q hq; omega)
  have fd := prod_dvd_prod_of_subset S (range (P+1)) (fun q => q+1) sub
  rw [← Nat.factorial_eq_prod_range_add_one] at fd
  have fbound := (Nat.factorization_le_iff_dvd nz (Nat.factorial_ne_zero _)).2 fd
  have linear := Nat.factorization_factorial_le_div_pred Nat.prime_two (P+1)
  have hp := fbound 2
  norm_num at linear
  have seed := factor_three_seed e
  omega


/-- With 3 as the unique repeated odd prime, its exponent is charged to an
explicit collection of distinct primes q with a 2,3-smooth successor. -/
theorem ternary_leaf_budget {n M : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3)
    (max : ∀ q∈n.primeFactors, q≤M) :
    ∃ L ⊆ n.primeFactors,
      (∀ q∈L, ∀ r : ℕ,r.Prime → r∣q+1 → r=2 ∨ r=3) ∧
      n.factorization 3 ≤ 1+Nat.log 3 (M+2)+L.card*Nat.log 3 M ∧
      L.card ≤ (Nat.log 2 (M+1)+1)*(Nat.log 3 (M+1)+1) := by
  have nz := hn.2.ne'
  have in3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,(dvd_pow_self 3 two_ne_zero).trans ((rep 3).mpr rfl).2.2,nz⟩
  have simple : ∀q∈n.primeFactors,q≠2 → q≠3 → n.factorization q=1 := by
    intro q hq q2 q3
    have qp := Nat.prime_of_mem_primeFactors hq
    have pos := qp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hq)
    have no : ¬2 ≤ n.factorization q := fun h =>
      q3 ((rep q).mp ⟨qp,q2,(qp.pow_dvd_iff_le_factorization nz).mpr h⟩)
    omega
  obtain ⟨odd,bal⟩ := kernel_balance_one hn in3 (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun q => q∉({3}:Finset ℕ))
  have sub : P ⊆ n.primeFactors := fun q hq => mem_of_mem_erase (mem_filter.mp hq).1
  have good : ∀q∈P,q.Prime ∧ q≠2 ∧ q≠3 ∧ q≤M := by
    intro q hq
    exact ⟨(odd q hq).1,(odd q hq).2,fun eq=>(mem_filter.mp hq).2 (mem_singleton.mpr eq),max q (sub hq)⟩
  change (2^n.factorization 2+1)*(1+3^n.factorization 3)*(∏ q∈P,(q+1)) =
    2^(n.factorization 2+1)*3^(n.factorization 3)*(∏ q∈P,q) at bal
  obtain ⟨L,lsub,supp,cost,num⟩ := shifted_ternary good bal
  have ab := binary_budget P (fun q hq => (good q hq).2.2.2) bal
  have pos := Nat.prime_two.factorization_pos_of_dvd nz (two_dvd_of_isUnitaryPerfect hn)
  have seed := (binary_seed_log pos.ne').trans (Nat.add_le_add_left (Nat.log_monotone ab) 1)
  exact ⟨L,lsub.trans sub,supp,(shifted_cost bal).trans (Nat.add_le_add seed cost),num⟩

/-- No term in this estimate is defined using the factorization of the ambient
unitary perfect number: its largest prime factor alone suffices. -/
theorem ternary_exponent_bound {n M : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3)
    (max : ∀ q∈n.primeFactors,q≤M) :
    n.factorization 3 ≤ 1+Nat.log 3 (M+2)+
      (Nat.log 2 (M+1)+1)*(Nat.log 3 (M+1)+1)*Nat.log 3 M := by
  obtain ⟨L,_,_,bound,num⟩ := ternary_leaf_budget hn rep max
  exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ num) _)

/-- Any maximal prime dividing the ternary seed has cubic-logarithmically
bounded multiplicative order. No exclusions on the exponents are needed. -/
theorem ternary_order_bound {n M : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3)
    (hfive : 5∣n) (max : ∀ q∈n.primeFactors,q≤M)
    (seed : M∣3^(n.factorization 3)+1) :
    orderOf (3:ZMod M) ≤ 2*(1+Nat.log 3 (M+2)+
      (Nat.log 2 (M+1)+1)*(Nat.log 3 (M+1)+1)*Nat.log 3 M) := by
  have five := max 5 (Nat.mem_primeFactors.mpr ⟨by decide,hfive,hn.2.ne'⟩)
  exact (first_order_bound five seed).trans (Nat.mul_le_mul_left _ (ternary_exponent_bound hn rep max))

/-- A single logarithm gives a convenient coarser bound for comparison with
a power of the exponent. -/
theorem ternary_exponent_cube {n M : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3)
    (max : ∀ q∈n.primeFactors,q≤M) :
    n.factorization 3+1 ≤ (Nat.log 2 (M+2)+2)^3 := by
  let L := Nat.log 2 (M+2)
  have m3 : Nat.log 3 (M+2) ≤ L := Nat.log_anti_left (by decide) (by decide)
  have l2 : Nat.log 2 (M+1) ≤ L := Nat.log_monotone (by omega)
  have l3 : Nat.log 3 (M+1) ≤ L := (Nat.log_monotone (b:=3) (show M+1≤M+2 by omega)).trans m3
  have l3' : Nat.log 3 M ≤ L := (Nat.log_monotone (b:=3) (show M≤M+2 by omega)).trans m3
  calc
    n.factorization 3+1 ≤ 1+Nat.log 3 (M+2)+
        (Nat.log 2 (M+1)+1)*(Nat.log 3 (M+1)+1)*Nat.log 3 M+1 :=
      Nat.add_le_add_right (ternary_exponent_bound hn rep max) 1
    _ ≤ 1+L+(L+1)*(L+1)*L+1 := by gcongr
    _ ≤ (L+2)^3 := by nlinarith

/-- For each fixed degree D, a polynomially bounded largest prime yields a
uniform bound on the ternary exponent itself. -/
theorem bounded_exponent_of_polynomial_prime (D : ℕ) :
    ∃ K : ℕ, ∀ {n M : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) →
    (∀ q∈n.primeFactors,q≤M) → M ≤ (n.factorization 3+1)^D →
    n.factorization 3 ≤ K := by
  have limit := tendsto_pow_const_div_const_pow_of_one_lt (3*D) (show (1:ℝ)<2 by norm_num)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (limit.eventually (gt_mem_nhds (show (0:ℝ)<1/12 by norm_num)))
  refine ⟨N^3, ?_⟩
  intro n M hn rep max low
  let x := Nat.log 2 (M+2)+2
  have cube : n.factorization 3+1 ≤ x^3 := ternary_exponent_cube hn rep max
  have dyadic : 2^x ≤ 4*(M+2) := by
    dsimp [x]
    rw [pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
  have poly : M ≤ x^(3*D) := by
    rw [pow_mul]
    exact low.trans (Nat.pow_le_pow_left cube D)
  have one : 1 ≤ x^(3*D) := Nat.one_le_pow _ _ (by dsimp [x]; omega)
  have short : x < N := by
    by_contra! hx
    have realBound := hN x hx
    change (x:ℝ)^(3*D)/(2:ℝ)^x < 1/12 at realBound
    have bound := (div_lt_div_iff₀ (by positivity : (0:ℝ)< 2^x) (by norm_num : (0:ℝ)<12)).mp realBound
    have cast : (12:ℝ)*(x:ℝ)^(3*D)<(2:ℝ)^x := by linarith only [bound]
    have natBound : 12*x^(3*D)<2^x := by exact_mod_cast cast
    omega
  exact (Nat.le_succ _).trans (cube.trans (Nat.pow_le_pow_left short.le 3))

/-- The first-hit bound asked for at the assigned node holds throughout the
polynomial-largest-prime case, with no restrictions on exponent residues. -/
theorem first_hit_of_polynomial_prime (D : ℕ) :
    ∃ K : ℕ, ∀ {n M : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) →
    (∀ q∈n.primeFactors,q≤M) → M ≤ (n.factorization 3+1)^D →
    M∣3^(n.factorization 3)+1 → ∃ j ≤ K, M∣3^j+1 := by
  obtain ⟨K,bound⟩ := bounded_exponent_of_polynomial_prime D
  exact ⟨K,fun hn rep max low seed => ⟨_,bound hn rep max low,seed⟩⟩

/-- Exact product form of the lower bound on the multiplicative index of a
maximal ternary-seed prime. -/
theorem ternary_index_bound {n M : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3)
    (hfive : 5∣n) (hm : M∈n.primeFactors) (max : ∀ q∈n.primeFactors,q≤M)
    (seed : M∣3^(n.factorization 3)+1) :
    M-1 ≤ ((M-1)/orderOf (3:ZMod M)) *
      (2*(1+Nat.log 3 (M+2)+(Nat.log 2 (M+1)+1)*(Nat.log 3 (M+1)+1)*Nat.log 3 M)) := by
  let : Fact M.Prime := ⟨Nat.prime_of_mem_primeFactors hm⟩
  have five := max 5 (Nat.mem_primeFactors.mpr ⟨by decide,hfive,hn.2.ne'⟩)
  have h0 : (3:ZMod M)≠0 := by
    intro eq
    have d : M∣3 := (ZMod.natCast_eq_zero_iff 3 M).mp (by simpa using eq)
    have := Nat.le_of_dvd (by decide : 0<3) d
    omega
  have dvd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
  calc
    M-1 = ((M-1)/orderOf (3:ZMod M))*orderOf (3:ZMod M) := (Nat.div_mul_cancel dvd).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (ternary_order_bound hn rep hfive max seed)

/-- In the assigned branch, a large ternary exponent forces a prime factor of
its own seed larger than any prescribed polynomial in that exponent. -/
theorem large_prime_factor_of_ternary_seed (D : ℕ) :
    ∃ K : ℕ, ∀ {n M : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) →
    M∈n.primeFactors → (∀ q∈n.primeFactors,q≤M) → M∣3^(n.factorization 3)+1 →
    K < n.factorization 3 → ∃ p : ℕ, p.Prime ∧ p∣3^(n.factorization 3)+1 ∧
      (n.factorization 3+1)^D < p := by
  obtain ⟨K,bound⟩ := bounded_exponent_of_polynomial_prime D
  refine ⟨K,?_⟩
  intro n M hn rep mem max seed large
  exact ⟨M,Nat.prime_of_mem_primeFactors mem,seed,lt_of_not_ge
    (fun low => (Nat.not_le_of_gt large) (bound hn rep max low))⟩

/-- An explicit sieve for the values, up to X, of the largest prime in the
ternary-seed branch. Its definition uses only ordinary integer factorization. -/
def candidates (X : ℕ) : Finset ℕ :=
  (range ((Nat.log 2 (X+2)+2)^3)).biUnion (fun j => (3^j+1).primeFactors)

theorem in_candidates {n M X : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) (p : M∈n.primeFactors)
    (max : ∀ q∈n.primeFactors,q≤M) (seed : M∣3^(n.factorization 3)+1)
    (limit : M≤X) : M∈candidates X := by
  refine mem_biUnion.mpr ⟨n.factorization 3,mem_range.mpr ?_,
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors p,seed,by positivity⟩⟩
  have cube := ternary_exponent_cube hn rep (fun q hq => (max q hq).trans limit)
  omega

private theorem odd_sum_sq (L : ℕ) : ∑ j∈range L, (2*j+1) = L^2 := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ,ih]; ring

/-- The sieve has bounded logarithmic mass. -/
theorem candidates_log_weight (X : ℕ) :
    (∑ p∈candidates X, Nat.log 2 p) ≤ (Nat.log 2 (X+2)+2)^6 := by
  let L := (Nat.log 2 (X+2)+2)^3
  let Q := ∏ j∈range L, (3^j+1)
  have pos : 0<Q := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  have sub : candidates X ⊆ Q.primeFactors := by
    intro p hp
    obtain ⟨j,hj,pj⟩ := mem_biUnion.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors pj,
      (Nat.dvd_of_mem_primeFactors pj).trans (Finset.dvd_prod_of_mem _ hj),pos.ne'⟩
  have small : Q ≤ 2^(L^2) := by
    rw [←odd_sum_sq,←Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro j hj
    have inc : 3^j ≤ 4^j := Nat.pow_le_pow_left (by decide) _
    have one : 1 ≤ 4^j := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ,pow_mul]
    norm_num
    omega
  have mass : 2^(∑ p∈candidates X,Nat.log 2 p) ≤ Q := by
    calc
      2^(∑ p∈candidates X,Nat.log 2 p) = ∏ p∈candidates X, 2^(Nat.log 2 p) :=
        (Finset.prod_pow_eq_pow_sum ..).symm
      _ ≤ ∏ p∈candidates X,p := Finset.prod_le_prod (by intros; positivity)
        (fun p hp => Nat.pow_log_le_self 2 (Nat.prime_of_mem_primeFactors (sub hp)).ne_zero)
      _ ≤ Q := Nat.le_of_dvd pos ((Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd _))
  have bound := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (mass.trans small)
  simpa only [L,←pow_mul] using bound

/-- In particular only O((log X)^6) distinct primes can occur below X. -/
theorem candidates_card (X : ℕ) : (candidates X).card ≤ (Nat.log 2 (X+2)+2)^6 := by
  apply le_trans _ (candidates_log_weight X)
  calc
    (candidates X).card = ∑ p∈candidates X,1 := by simp
    _ ≤ ∑ p∈candidates X,Nat.log 2 p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨j,_,pj⟩ := mem_biUnion.mp hp
      exact Nat.le_log_of_pow_le (by decide) (by simpa using (Nat.prime_of_mem_primeFactors pj).two_le)

theorem candidates_mono {X Y : ℕ} (h : X≤Y) : candidates X ⊆ candidates Y := by
  intro p hp
  obtain ⟨j,hj,pj⟩ := mem_biUnion.mp hp
  refine mem_biUnion.mpr ⟨j,mem_range.mpr ((mem_range.mp hj).trans_le ?_),pj⟩
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_monotone (Nat.add_le_add_right h 2)) 2) 3

/-- Retain a candidate only when its first hit is already allowed at its own size. -/
def screened (X : ℕ) : Finset ℕ :=
  (candidates X).filter (fun p => p≤X ∧ p∈candidates p)

theorem in_screened {n M X : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) (p : M∈n.primeFactors)
    (max : ∀ q∈n.primeFactors,q≤M) (seed : M∣3^(n.factorization 3)+1)
    (limit : M≤X) : M∈screened X :=
  mem_filter.mpr ⟨in_candidates hn rep p max seed limit,limit,in_candidates hn rep p max seed le_rfl⟩

private theorem dyadic_count (k : ℕ) (hk : 0<k) (T : Finset ℕ)
    (lim : ∀p∈T,p<2^k) (self : ∀p∈T,p∈candidates p) : T.card ≤ 4096*k^5 := by
  classical
  induction k using Nat.strong_induction_on generalizing T with
  | h k ih =>
    by_cases tiny : k<4
    · have sub : T ⊆ range (2^k) := fun p hp => mem_range.mpr (lim p hp)
      have card := card_le_card sub
      rw [card_range] at card
      interval_cases k <;> norm_num at * <;> omega
    let h := k/2
    have hpos : 0<h := by dsimp [h]; omega
    have hk' : h<k := by dsimp [h]; omega
    let A := T.filter (fun p => p<2^h)
    let B := T.filter (fun p => ¬p<2^h)
    have aa := ih h hk' hpos A (fun p hp => (mem_filter.mp hp).2)
      (fun p hp => self p (mem_filter.mp hp).1)
    have sub : B⊆candidates (2^k) := by
      intro p hp
      have pt := (mem_filter.mp hp).1
      exact candidates_mono (lim p pt).le (self p pt)
    have hb : h*B.card ≤ (Nat.log 2 (2^k+2)+2)^6 := by
      calc
        h*B.card = ∑ p∈B,h := by simp [Nat.mul_comm]
        _ ≤ ∑ p∈B,Nat.log 2 p := sum_le_sum (fun p hp => Nat.le_log_of_pow_le
          (by decide) (Nat.le_of_not_lt (mem_filter.mp hp).2))
        _ ≤ ∑ p∈candidates (2^k),Nat.log 2 p := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
        _ ≤ _ := candidates_log_weight _
    have h2 : 2 ≤ 2^k := Nat.le_self_pow (by omega) _
    have loglim : Nat.log 2 (2^k+2) ≤ k+1 := by
      have l : 2^k+2 ≤ 2^(k+1) := by rw [pow_succ]; omega
      simpa [Nat.log_pow (by decide : 1<2)] using Nat.log_monotone (b:=2) l
    have cut : Nat.log 2 (2^k+2)+2 ≤ 4*h := by dsimp [h]; omega
    have upper : h*B.card ≤ h*(4096*h^5) := by
      calc
        h*B.card ≤ (4*h)^6 := hb.trans (Nat.pow_le_pow_left cut _)
        _ = _ := by ring
    have bb := Nat.le_of_mul_le_mul_left upper hpos
    have combine : A.card+B.card=T.card := card_filter_add_card_filter_not _
    have scale : 2*h≤k := by dsimp [h]; omega
    have expand : 2*(4096*h^5) ≤ 4096*k^5 := by
      calc
        2*(4096*h^5) ≤ 4096*(2*h)^5 := by rw [mul_pow]; nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale _)
    omega

/-- The self-screened list of all possible maximal primes up to X has
O((log X)^5) members. The argument applies the logarithmic mass estimate
only to the range between 2^(k/2) and 2^k, then recurs on the lower range. -/
theorem screened_card (X : ℕ) :
    (screened X).card ≤ 4096*(Nat.log 2 (X+1)+1)^5 := by
  apply dyadic_count _ (Nat.succ_pos _)
  · intro p hp
    have cut := Nat.lt_pow_succ_log_self (b:=2) (by decide : 1<2) (X+1)
    exact (mem_filter.mp hp).2.1.trans_lt ((Nat.lt_succ_self X).trans cut)
  · intro p hp
    exact (mem_filter.mp hp).2.2

end TernaryPathCost
