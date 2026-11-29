import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H2_R1
import Mathlib

/-!
# Bounded valuation contributions and the least exceptional supplier of 65537

The component-product identity comes from the project's first reduction of Erdős 1052.
The supplier lifting criterion used in `actual_supplier` is due to @cbastean (#52444).
The half-order viewpoint appears in @cbastean's earlier reductions. The local estimates
for rank eight and the simple-prime paths are in @Dolcruz's #61933. The numerical
factor 401 of 2·65537²−1 and the candidate 8·65537²−1 occur in earlier project tables,
including @jaredsaintaubin's commit 821e56c89b5. The binary-power Lucas checker below
is reused from gdyan2022's earlier Erdős 1052 three-squares certificate. Here the full lift sieve certifies
all 65537 residues. Both numerical lower bounds are sharp for the indicated local
arithmetic conditions. Global finiteness of unitary-perfect numbers remains open.
-/
namespace SquareSupplierCore

/-- The exponent for a supplier can be compressed to a divisor of half the residue group order. -/
def core (e r : ℕ) : ℕ := e.gcd ((r - 1) / 2)

theorem unit_power {b e r : ℕ} (hr : r.Prime) (hro : r ≠ 2)
    (he : 0 < e) (h : r ∣ b ^ e + 1) :
    r ∣ b ^ core e r + 1 ∧ Odd (e / core e r) := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (2 < r) := ⟨by have := hr.two_le; omega⟩
  have hcop : Nat.Coprime b r := (hr.coprime_iff_not_dvd.mpr (fun hd =>
    hr.not_dvd_one ((Nat.dvd_add_right (hd.trans (dvd_pow_self b he.ne'))).mp h))).symm
  have hneg : (b : ZMod r)^e = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hflt : (b : ZMod r) ^ (r-1) = 1 := by
    have hx := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hr] at hx
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
  have htwo : (b : ZMod r) ^ (2*e) = 1 := by rw [Nat.mul_comm, pow_mul, hneg]; norm_num
  have hrhalf : 2*((r-1)/2) = r-1 := by obtain ⟨j,hj⟩ := hr.even_sub_one hro; omega
  have hdeg : orderOf (b : ZMod r) ∣ 2 * core e r := by
    unfold core
    rw [← Nat.gcd_mul_left, hrhalf]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one htwo) (orderOf_dvd_of_pow_eq_one hflt)
  have hsquare : ((b : ZMod r) ^ core e r)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm]
    exact orderOf_dvd_iff_pow_eq_one.mp hdeg
  have hcdiv : core e r ∣ e := Nat.gcd_dvd_left _ _
  have hrepr : core e r * (e / core e r) = e := Nat.mul_div_cancel' hcdiv
  have he' : ((b : ZMod r)^core e r)^(e / core e r) = -1 := by rw [← pow_mul, hrepr, hneg]
  have ho : Odd (e / core e r) := by
    rcases Nat.even_or_odd (e / core e r) with ⟨j,hj⟩ | hodd
    · rw [hj, ← two_mul, pow_mul, hsquare, one_pow] at he'
      exact (ZMod.neg_one_ne_one he'.symm).elim
    · exact hodd
  have hsmall : (b : ZMod r) ^ core e r = -1 := by
    obtain ⟨j,hj⟩ := ho
    rw [hj, pow_succ, pow_mul, hsquare, one_pow, one_mul] at he'
    exact he'
  refine ⟨(ZMod.natCast_eq_zero_iff _ _).mp ?_, ho⟩
  push_cast
  rw [hsmall, neg_add_cancel]

/-- The complete contribution to r consists of its bounded base layer and v_r(e). -/
theorem bounded_valuation {b e r : ℕ} (hr : r.Prime) (hro : r ≠ 2)
    (he : 0 < e) (h : r ∣ b^e+1) :
    (b^e+1).factorization r = (b^core e r+1).factorization r + e.factorization r := by
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨hdiv,ho⟩ := unit_power hr hro he h
  have hcdiv : core e r ∣ e := Nat.gcd_dvd_left _ _
  have hrepr : core e r * (e / core e r) = e := Nat.mul_div_cancel' hcdiv
  have hcp : 0 < core e r := Nat.gcd_pos_of_pos_left _ he
  have hsmall : core e r < r := by
    have hh : 0 < (r-1)/2 := by have := hr.two_le; omega
    have := Nat.le_of_dvd hh (Nat.gcd_dvd_right e ((r-1)/2))
    unfold core
    omega
  have hnot : ¬ r ∣ b^core e r := fun hd => hr.not_dvd_one ((Nat.dvd_add_right hd).mp hdiv)
  have hval := padicValNat.pow_add_pow (x:=b^core e r) (y:=1) (hr.odd_of_ne_two hro) hdiv hnot ho
  rw [← pow_mul, hrepr,one_pow] at hval
  have heq := Nat.factorization_mul hcp.ne' ho.pos.ne'
  have hsum := DFunLike.congr_fun heq r
  simp only [hrepr, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd
    (Nat.not_dvd_of_pos_of_lt hcp hsmall), zero_add] at hsum
  simp only [Nat.factorization_def _ hr] at hsum ⊢
  omega

/-- A bounded residue test detects all suppliers, including components outside the support. -/
theorem supplier_iff {b e r : ℕ} (hr : r.Prime) (hro : r ≠ 2) (he : 0 < e) :
    r ∣ b^e+1 ↔ r ∣ b^core e r+1 ∧ Odd (e/core e r) := by
  refine ⟨unit_power hr hro he, ?_⟩
  rintro ⟨hd,ho⟩
  have hrepr : core e r * (e / core e r) = e := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hl := ho.nat_add_dvd_pow_add_pow (b ^ core e r) 1
  rw [←pow_mul,hrepr,one_pow] at hl
  exact hd.trans hl

/-- The valuation at any odd prime r of a unitary-perfect number can be obtained by
    testing only powers with exponent at most (r-1)/2 and inspecting the component exponents. -/
theorem bounded_balance {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hro : r ≠ 2) :
    n.factorization r = ∑ p ∈ n.primeFactors,
      if r ∣ p ^ core (n.factorization p) r + 1 ∧ Odd (n.factorization p / core (n.factorization p) r)
      then (p ^ core (n.factorization p) r + 1).factorization r + (n.factorization p).factorization r
      else 0 := by
  have hprod := congrArg (fun k : ℕ => k.factorization r) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod (fun p hp => by omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hro), Nat.zero_add] at hprod
  rw [←hprod]
  apply Finset.sum_congr rfl
  intro p hp
  have he := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  rw [Nat.add_comm 1]
  split_ifs with htest
  · exact bounded_valuation hr hro he ((supplier_iff hr hro he).mpr htest)
  · exact Nat.factorization_eq_zero_of_not_dvd fun hd => htest ((supplier_iff hr hro he).mp hd)

/-- A square contribution not arising from the exponent is already present at a bounded layer. -/
theorem square_in_core {b e r : ℕ} (hr : r.Prime) (hro : r ≠ 2)
    (he : 0 < e) (h : r^2 ∣ b^e+1) (hex : ¬r ∣ e) : r^2 ∣ b^core e r+1 := by
  have hd := (dvd_pow_self r (by decide : 2 ≠ 0)).trans h
  have hv := bounded_valuation hr hro he hd
  have hh := (hr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp h
  change 2 ≤ (b^e+1).factorization r at hh
  apply (hr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr
  change 2 ≤ (b^core e r+1).factorization r
  simp only [Nat.factorization_eq_zero_of_not_dvd hex, add_zero] at hv
  exact hv ▸ hh

/-- A supplier with exponent coprime to (r−1)/2 must be large or even. -/
theorem coprime_supplier_floor {b e r : ℕ} (hr : r.Prime) (hro : r ≠ 2)
    (he : 0 < e) (h : r^2 ∣ b^e+1) (hex : ¬r ∣ e) (hodd : Odd b)
    (hcop : Nat.Coprime e ((r-1)/2)) : 2*r^2 ≤ b+1 := by
  have hd := square_in_core hr hro he h hex
  change e.gcd ((r-1)/2) = 1 at hcop
  simp only [core, hcop, pow_one] at hd
  obtain ⟨j,hj⟩ := hd
  have hpositive : 0 < j := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hj; omega)
  have hjEven : Even j := by
    have hprod : Even (r^2*j) := hj ▸ hodd.add_odd odd_one
    exact (Nat.even_mul.mp hprod).resolve_left (by have hh := (hr.odd_of_ne_two hro).pow (n := 2); rcases hh with ⟨a,ha⟩; rintro ⟨j,hj⟩; omega)
  obtain ⟨k,hk⟩ := hjEven
  have h2 : 2 ≤ j := by omega
  rw [hj,Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ h2

/-- Once the component 5 supplies the unique three, every other odd-exponent
    component (apart from 3 itself) has base 1 modulo three. -/
theorem unspent_three {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3^2 ∣ n) (h5 : n.factorization 5 = 1) (hp : p ∈ n.primeFactors)
    (h3p : p ≠ 3) (h5p : p ≠ 5) (ho : Odd (n.factorization p)) : p % 3 = 1 := by
  have hm5 : 5 ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_five, ?_, hn.2.ne'⟩
    exact (Nat.prime_five.dvd_iff_one_le_factorization hn.2.ne').mpr h5.ge
  have htotal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hrest := Finset.prod_erase_mul n.primeFactors (fun x => 1+x^n.factorization x) hm5
  rw [htotal,h5] at hrest
  norm_num only [pow_one, Nat.reduceAdd] at hrest
  have hp3 : ¬ 3 ∣ p := fun hd => h3p ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
    (Nat.prime_of_mem_primeFactors hp)).mp hd).symm
  have h3shift : ¬ 3 ∣ p+1 := by
    intro hd
    have hs : 3 ∣ 1+p^n.factorization p := by
      rw [Nat.add_comm]
      exact hd.trans (by simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow p 1)
    have hrest3 := hs.trans (Finset.dvd_prod_of_mem (s:=n.primeFactors.erase 5)
      (fun x => 1+x^n.factorization x) (Finset.mem_erase.mpr ⟨h5p,hp⟩))
    obtain ⟨j,hj⟩ := hrest3
    rw [hj] at hrest
    exact h3 ⟨j,by omega⟩
  omega

/-- For the Fermat target 65537, odd exponents and the spent 3 force an
    exceptional prime supplier above 34 billion. -/
theorem fermat_odd_floor {p e : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (ho : Odd e) (hex : ¬65537 ∣ e) (hs : 65537^2 ∣ p^e+1) : 34360786951 ≤ p := by
  have hcore : core e 65537 = 1 := (ho.coprime_two_right.pow_right 15 : Nat.Coprime e (2^15))
  have hd := square_in_core (by norm_num1 : Nat.Prime 65537) (by decide) ho.pos hs hex
  rw [hcore,pow_one] at hd
  obtain ⟨j,hj⟩ := hd
  norm_num1 at hj
  clear hcore hex hs ho
  have hp2 : p ≠ 2 := by clear * - hp3; omega
  obtain ⟨i,hi⟩ := hp.odd_of_ne_two hp2
  by_contra! hsmall
  have hjlt : j < 8 := by clear * - hj hsmall; omega
  have hj2 : j = 2 := by
    clear * - hj hjlt hi hp3
    interval_cases j <;> omega
  have heq : p = 8590196737 := by clear * - hj hj2; omega
  rw [heq] at hp
  exact (show ¬ Nat.Prime 8590196737 from Nat.not_prime_of_dvd_of_lt
    (m:=401) (by decide) (by decide) (by decide)) hp

end SquareSupplierCore

namespace FermatSupplier

def modulus : ℕ := 65537^2

def squares (a : ℕ) : ℕ → ℕ
  | 0 => a % modulus
  | k + 1 => let b := squares a k; (b*b) % modulus

def lift (a : ℕ) : ℕ := (squares a 16 * a) % modulus

theorem squares_eq (a k : ℕ) : squares a k = a ^ (2^k) % modulus := by
  induction k with
  | zero => simp [squares]
  | succ k ih => rw [squares, ih, ←Nat.mul_mod, pow_succ, pow_mul, pow_two]

theorem lift_eq (a : ℕ) : lift a = a^65537 % modulus := by
  rw [lift, squares_eq, Nat.mod_mul_mod, ←pow_succ]
  rfl

def test (a : ℕ) : Bool :=
  let p := lift a
  decide (2168671 ≤ p) || decide (p ≤ 1) ||
    [2,3,7,11,13,23,157].any (fun d => decide (d ∣ p ∧ d < p))

def block : ℕ → ℕ → Bool
  | 0, a => test a
  | k+1, a => block k a && block k (a+2^k)

lemma covered {k a : ℕ} (h : block k a = true) {x : ℕ} (hl : a ≤ x) (hu : x < a+2^k) :
    test x = true := by
  induction k generalizing a with
  | zero =>
    have hh : x = a := by simp at hu; omega
    subst x
    exact h
  | succ k ih =>
    rw [block,Bool.and_eq_true] at h
    rw [pow_succ] at hu
    by_cases hm : x < a + 2^k
    · exact ih h.1 hl hm
    · exact ih h.2 (by omega) (by omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1500000 in
theorem all_blocks : block 16 0 = true := by decide +kernel

/-- The least prime that can occur as a Teichmüller supplier for 65537. -/
theorem prime_supplier_floor {p : ℕ} (hp : p.Prime)
    (hl : p ≡ (p%65537)^65537 [MOD 65537^2]) : 2168671 ≤ p := by
  by_contra! hbound
  have hlt : p < modulus := by change p < 4295098369; omega
  have heq : p = lift (p%65537) := by
    calc
      p = p % modulus := (Nat.mod_eq_of_lt hlt).symm
      _ = (p%65537)^65537 % modulus := hl
      _ = lift (p%65537) := (lift_eq _).symm
  have hsmall : p%65537 < 65537 := Nat.mod_lt _ (by decide)
  have ht : test (p%65537) = true := by
    by_cases hs : p%65537 < 65536
    · exact covered all_blocks (Nat.zero_le _) hs
    · rw [show p%65537 = 65536 by omega]
      decide +kernel
  simp only [test,←heq,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ht
  rcases ht with (hm|hm)|⟨d,hd,hw⟩
  · omega
  · have := hp.two_le; omega
  · have h2 : 2 ≤ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with h|h|h|h|h|h|h <;> omega
    exact (Nat.not_prime_of_dvd_of_lt hw.1 h2 hw.2) hp

set_option maxRecDepth 10000 in
/-- Complete exponent characterization for the first prime in the sieve. -/
theorem first_prime_period (e : ℕ) :
    65537^2 ∣ 2168671^e+1 ↔ e%65536 = 32768 := by
  let x : ZMod modulus := 2168671
  have hrem : 2168671^32768 % modulus = 4295098368 := by
    have hv : squares 2168671 15 = 4295098368 := by decide +kernel
    have hs := squares_eq 2168671 15
    rw [show (2:ℕ)^15 = 32768 by decide] at hs
    exact hs.symm.trans hv
  have hmod : 2168671^32768 ≡ 4295098368 [MOD modulus] := hrem
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  rw [Nat.cast_pow] at hcast
  have hhalf : x^32768 = -1 := hcast.trans (by decide +kernel)
  have horder : orderOf x = 65536 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply orderOf_eq_prime_pow (p:=2) (n:=15)
    · rw [show (2:ℕ)^15=32768 by decide,hhalf]
      decide +kernel
    · rw [show (2:ℕ)^(15+1)=32768*2 by decide,pow_mul,hhalf]
      norm_num
  have hf : IsOfFinOrder x := orderOf_pos_iff.mp (horder ▸ (by decide))
  change modulus ∣ 2168671^e+1 ↔ _
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast
  change x^e+1=0 ↔ _
  have same := hf.pow_inj_mod (n:=e) (m:=32768)
  rw [horder, show (32768:ℕ)%65536=32768 by decide,hhalf] at same
  exact ⟨fun h => same.mp (eq_neg_of_add_eq_zero_left h), fun h => by rw [same.mpr h]; ring⟩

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

private theorem large_witness_prime : Nat.Prime 34360786951 := by
  apply lucas_factors 34360786951 3 [2,3,5,5,7,7,107,43691]
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
  · decide +kernel
  · decide +kernel

/-- The local arithmetic hypotheses attain the general and odd-exponent bounds. -/
theorem local_witnesses :
    Nat.Prime 2168671 ∧ 65537^2 ∣ 2168671^32768 + 1 ∧ ¬65537 ∣ 32768 ∧
    Nat.Prime 34360786951 ∧ 34360786951 % 3 = 1 ∧ 65537^2 ∣ 34360786951+1 := by
  exact ⟨by norm_num1, (first_prime_period _).mpr (by decide), by decide, large_witness_prime, by decide, by decide⟩

/-- Application in the exceptional-supplier branch of #52444. The two spent-prime
    hypotheses follow there because 3 and 5 are simple and 5 divides n. -/
theorem actual_supplier {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hpr : p ≠ 65537) (hthree : ¬3^2 ∣ n) (hfive : n.factorization 5=1)
    (hex : ¬65537 ∣ n.factorization p) (hs : 65537 ∣ p^n.factorization p+1)
    (hl : p ≡ (p%65537)^65537 [MOD 65537^2]) :
    2168671 ≤ p ∧ (p = 2168671 → n.factorization p % 65536 = 32768) ∧
      (Odd (n.factorization p) → 34360786951 ≤ p) := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have he := hpp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hsq := (SquareSupplier.square_iff_exponent_or_lift hpp he (by norm_num1) (by decide) hpr hs).mpr (Or.inr hl)
  have hfloor := prime_supplier_floor hpp hl
  refine ⟨hfloor, ?_, ?_⟩
  · rintro rfl
    exact (first_prime_period _).mp hsq
  · intro ho
    have hm := SquareSupplierCore.unspent_three hn hthree hfive hp (by omega) (by omega) ho
    exact SquareSupplierCore.fermat_odd_floor hpp hm ho hex hsq

end FermatSupplier
