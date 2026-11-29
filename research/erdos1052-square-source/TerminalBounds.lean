import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1
import Mathlib

/-! Binary and small-base terminals for the ascent in #90226. An initial
square p^2 divides one of the actual component shifts. If its trace reaches
the binary shift with 1 <= v_2(n) <= 64, then p <= 43. A table gives a
separate bound for every binary exponent, including thirteen exclusions.
The conclusion holds even when other odd primes have multiple suppliers.
Another certificate excludes smaller endpoints at ten prime bases up to
their specified exponents.

Each odd step takes an actual full prime power of the previous shift.
Every factorization and all primality certificates are checked by Lean.
These are bounds on square witnesses in unitary perfect numbers; the
arithmetic tree does not assert that its paths are jointly realizable.
The ascent was developed for @ryansolves' single-shift question (#45416).
-/
/- Trace a full odd prime-power component back to its first shared prime
or to the binary shift. A unique odd supplier at least doubles the excess
of the component above one. No disjointness of the whole graph is assumed. -/
namespace SquareAscent
open Finset

def V (n r : ℕ) := r ^ n.factorization r
def Shared (n r : ℕ) : Prop := ∃ q ∈ n.primeFactors, ∃ t ∈ n.primeFactors,
  q ≠ t ∧ r ∣ 1+V n q ∧ r ∣ 1+V n t
def Edge (n : ℕ) (x y : ℕ × ℕ) : Prop :=
  y.2 = x.2+1 ∧ y.1 ∈ n.primeFactors.erase 2 ∧ ¬Shared n x.1 ∧
  V n x.1 ∣ 1+V n y.1 ∧ 2*(V n x.1-1) ≤ V n y.1-1

private theorem bal {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ q ∈ n.primeFactors,(1+V n q) = 2*n :=
  (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2

private theorem parts {n p : ℕ} (h : p ∈ n.primeFactors.erase 2) :
    p.Prime ∧ p ≠ 2 ∧ Odd (V n p) ∧ 3 ≤ V n p := by
  obtain ⟨ne,mem⟩ := mem_erase.mp h
  obtain ⟨hp,pn,n0⟩ := Nat.mem_primeFactors.mp mem
  have pe := hp.factorization_pos_of_dvd n0 pn
  have big : p ≤ V n p := Nat.le_self_pow pe.ne' _
  exact ⟨hp,ne,(hp.odd_of_ne_two ne).pow,by have := hp.two_le; omega⟩

private theorem supplier {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors.erase 2) (alone : ¬Shared n p) :
    ∃ t ∈ n.primeFactors, V n p ∣ 1+V n t := by
  have pr := (parts hp).1
  have dvd : p ∣ ∏ q ∈ n.primeFactors,(1+V n q) := by
    rw [bal hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hp)) _
  obtain ⟨t,ht,dt⟩ := (pr.prime.dvd_finsetProd_iff _).mp dvd
  have valuation := congrArg (fun z:ℕ => z.factorization p) (bal hn)
  rw [Nat.factorization_prod_apply (g:=fun q => 1+V n q) (fun _ _ => by omega),
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.prime_two.factorization,Finsupp.single_eq_of_ne (parts hp).2.1,zero_add] at valuation
  have term : (∑ q ∈ n.primeFactors,(1+V n q).factorization p) = (1+V n t).factorization p := by
    apply sum_eq_single t
    · intro q hq ne
      exact Nat.factorization_eq_zero_of_not_dvd (fun d => alone ⟨q,hq,t,ht,ne,d,dt⟩)
    · exact fun missing => (missing ht).elim
  exact ⟨t,ht,(pr.pow_dvd_iff_le_factorization (by omega : 1+V n t≠0)).mpr
    (term.symm.trans valuation).ge⟩

private theorem growth {n p t : ℕ} (hp : p ∈ n.primeFactors.erase 2)
    (ht : t ∈ n.primeFactors.erase 2) (d : V n p ∣ 1+V n t) :
    2*(V n p-1) ≤ V n t-1 := by
  obtain ⟨k,eq⟩ := d
  have po := (parts hp).2.2.1
  have ot := (parts ht).2.2.1
  have pk := (parts hp).2.2.2
  have even : 2 ∣ 1+V n t := by obtain ⟨z,hz⟩ := ot; exact ⟨z+1,by omega⟩
  have ek := (Nat.prime_two.dvd_mul.mp (eq ▸ even)).resolve_left po.not_two_dvd_nat
  have kp : k≠0 := by rintro rfl; simp at eq
  have k2 : 2≤k := by omega
  have big := Nat.mul_le_mul_left (V n p) k2
  rw [←eq,Nat.mul_comm _ 2] at big
  omega

/-- A certificate keeps the number of steps, the actual prime-power divisibility
at each step, the absence of an intermediate shared source and the terminal type. -/
theorem classify {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors.erase 2) :
    ∃ k r : ℕ, r ∈ n.primeFactors.erase 2 ∧
      Relation.ReflTransGen (Edge n) (p,0) (r,k) ∧
      2^k*(V n p-1) ≤ V n r-1 ∧
      ((¬Shared n r ∧ V n r ∣ 1+V n 2) ∨ Shared n r) := by
  classical
  let target := ∃ k r : ℕ, r ∈ n.primeFactors.erase 2 ∧
    Relation.ReflTransGen (Edge n) (p,0) (r,k) ∧ 2^k*(V n p-1) ≤ V n r-1 ∧
    ((¬Shared n r ∧ V n r ∣ 1+V n 2) ∨ Shared n r)
  suffices walk : ∀ b k s : ℕ, n-V n s=b → s ∈ n.primeFactors.erase 2 →
      Relation.ReflTransGen (Edge n) (p,0) (s,k) → 2^k*(V n p-1) ≤ V n s-1 → target by
    exact walk _ 0 p rfl hp .refl (by simp)
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro k s rank hs trace weight
    by_cases shared : Shared n s
    · exact ⟨k,s,hs,trace,weight,Or.inr shared⟩
    obtain ⟨t,ht,div⟩ := supplier hn hs shared
    by_cases binary : t=2
    · exact ⟨k,s,hs,trace,weight,Or.inl ⟨shared,binary ▸ div⟩⟩
    have oddt := mem_erase.mpr ⟨binary,ht⟩
    have grow := growth hs oddt div
    have bound : V n t ≤ n := Nat.ordProj_le t hn.2.ne'
    have descent : n-V n t < b := by have := (parts hs).2.2.2; omega
    have next : Edge n (s,k) (t,k+1) := ⟨rfl,oddt,shared,div,grow⟩
    apply ih _ descent (k+1) t rfl oddt (trace.tail next)
    calc
      _ = 2*(2^k*(V n p-1)) := by ring
      _ ≤ 2*(V n s-1) := Nat.mul_le_mul_left 2 weight
      _ ≤ _ := grow

#print axioms classify
end SquareAscent

/- Finite certificates for all square witnesses with a specified terminal
prime power. A unique receiving prime obtains exactly its full valuation
from the given supplier. At a shared terminal the certificate can only
overestimate the set of possible descending paths. -/
namespace SquareRootTable
open Finset SquareAscent

inductive Good (b : ℕ) : ℕ → Prop where
  | node {X : ℕ} (sq : ∀ p : ℕ, p.Prime → p≠2 → p^2 ∣ X → p≤b)
      (child : ∀ t : ℕ, t.Prime → t≠2 → t∣X+1 → Good b (t^(X+1).factorization t)) :
      Good b X

def Factors (P : ℕ → Prop) (X : ℕ) : Prop :=
  ∀ t : ℕ, t.Prime → t≠2 → t ∣ X → P (t^X.factorization t)

theorem one (P : ℕ → Prop) : Factors P 1 :=
  fun _ tp _ d => (tp.not_dvd_one d).elim

theorem factor {P : ℕ → Prop} {p e w : ℕ} (hp : p.Prime) (hw : w≠0)
    (out : ¬p ∣ w) (head : p≠2 → P (p^e)) (tail : Factors P w) :
    Factors P (p^e*w) := by
  intro t tp odd div
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hw,Finsupp.add_apply]
  by_cases same : t=p
  · subst t
    rw [Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd out,add_zero]
    exact head odd
  · have neq : ¬t∣p^e := fun d => same ((Nat.prime_dvd_prime_iff_eq tp hp).mp (tp.dvd_of_dvd_pow d))
    rw [Nat.factorization_eq_zero_of_not_dvd neq,zero_add]
    exact tail t tp odd ((tp.dvd_mul.mp div).resolve_left neq)

theorem checkNode {b a e : ℕ} (ap : a.Prime) (weak : e=1 ∨ a≤b ∨ a=2)
    (children : Factors (Good b) (a^e+1)) : Good b (a^e) := by
  refine .node ?_ children
  intro p pp odd sq
  have d := (dvd_pow_self p (by decide : 2≠0)).trans sq
  have same := (Nat.prime_dvd_prime_iff_eq pp ap).mp (pp.dvd_of_dvd_pow d)
  subst p
  rcases weak with rfl|h|rfl
  · rw [pow_one] at sq
    exact False.elim (by
      have := Nat.le_of_dvd ap.pos sq
      have big := ap.two_le
      nlinarith)
  · exact h
  · exact (odd rfl).elim

/-- Follow a certificate downwards through each actual unique supplier. -/
theorem trace {n p k r b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pm : p ∈ n.primeFactors.erase 2) (path : Relation.ReflTransGen (Edge n) (p,0) (r,k))
    (sq : p^2 ∣ V n p) (good : Good b (V n r)) : p≤b := by
  have bal : ∏s∈n.primeFactors,(1+V n s)=2*n :=
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have all {z : ℕ×ℕ} (walk : Relation.ReflTransGen (Edge n) (p,0) z) :
      z.1 ∈ n.primeFactors.erase 2 ∧ (Good b (V n z.1) → p≤b) := by
    induction walk with
    | refl =>
      refine ⟨pm,?_⟩
      intro g
      cases g with
      | node self _ =>
        exact self p (Nat.prime_of_mem_primeFactors (mem_of_mem_erase pm)) (ne_of_mem_erase pm) sq
    | @tail x y pre step ih =>
      obtain ⟨_,ym,_,dvd,_⟩ := step
      obtain ⟨xm,prior⟩ := ih
      have xp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase xm)
      have expo := xp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase xm))
      have xdvd := (dvd_pow_self x.1 expo.ne').trans dvd
      have fact : (1+V n y.1).factorization x.1=n.factorization x.1 := by
        apply le_antisymm _ ((xp.pow_dvd_iff_le_factorization (by omega : 1+V n y.1≠0)).mp dvd)
        have divides := dvd_prod_of_mem (fun s => 1+V n s) (mem_of_mem_erase ym)
        rw [bal] at divides
        have upper := (Nat.factorization_le_iff_dvd (by omega : 1+V n y.1≠0)
          (by have := hn.2; omega : 2*n≠0)).mpr divides x.1
        simpa only [Nat.factorization_mul (by decide : 2≠0) hn.2.ne',Finsupp.add_apply,
          Nat.prime_two.factorization,Finsupp.single_eq_of_ne (ne_of_mem_erase xm),zero_add] using upper
      refine ⟨ym,?_⟩
      intro g
      cases g with
      | node _ child =>
        have gg := child x.1 xp (ne_of_mem_erase xm) (by simpa only [Nat.add_comm 1] using xdvd)
        rw [Nat.add_comm _ 1,fact] at gg
        exact prior gg
  exact (all path).2 good

#print axioms trace

/-- A binary terminal receives its full prime power from the binary shift.
An arithmetic certificate for the binary component therefore bounds the
initial square regardless of how many shared primes occur elsewhere. -/
theorem binary_trace {n p k r b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pm : p ∈ n.primeFactors.erase 2) (path : Relation.ReflTransGen (Edge n) (p,0) (r,k))
    (sq : p^2 ∣ V n p) (rm : r ∈ n.primeFactors.erase 2) (seed : V n r ∣ 1+V n 2)
    (good : Good b (V n 2)) : p≤b := by
  have rp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase rm)
  have two : 2∈n.primeFactors := by
    by_contra h
    have zero := Nat.factorization_eq_zero_of_not_dvd (fun d => h
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,hn.2.ne'⟩))
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with rfl|rfl|rfl <;>
      exact h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by decide,by decide⟩)
  have bal : ∏s∈n.primeFactors,(1+V n s)=2*n :=
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have rd := (dvd_pow_self r (rp.factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase rm))).ne').trans seed
  have fact : (1+V n 2).factorization r=n.factorization r := by
    apply le_antisymm _ ((rp.pow_dvd_iff_le_factorization (by omega : 1+V n 2≠0)).mp seed)
    have divides := dvd_prod_of_mem (fun s => 1+V n s) two
    rw [bal] at divides
    have upper := (Nat.factorization_le_iff_dvd (by omega : 1+V n 2≠0)
      (by have := hn.2; omega : 2*n≠0)).mpr divides r
    simpa only [Nat.factorization_mul (by decide : 2≠0) hn.2.ne',Finsupp.add_apply,
      Nat.prime_two.factorization,Finsupp.single_eq_of_ne (ne_of_mem_erase rm),zero_add] using upper
  cases good with
  | node _ children =>
    have gr := children r rp (ne_of_mem_erase rm) (by simpa only [Nat.add_comm 1] using rd)
    rw [Nat.add_comm _ 1,fact] at gr
    exact trace hn pm path sq gr

#print axioms binary_trace

theorem observed {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime) (odd : p≠2)
    (hq : q∈n.primeFactors) (sq : p^2 ∣ 1+V n q) :
    p ∈ n.primeFactors.erase 2 ∧ p^2 ∣ V n p := by
  have bal : ∏s∈n.primeFactors,(1+V n s)=2*n :=
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have total := sq.trans (dvd_prod_of_mem (fun s => 1+V n s) hq)
  rw [bal] at total
  have pn := (((Nat.coprime_primes pp Nat.prime_two).mpr odd).pow_left 2).dvd_of_dvd_mul_left total
  exact ⟨mem_erase.mpr ⟨odd,Nat.mem_primeFactors.mpr ⟨pp,
    (dvd_pow_self p (by decide : 2≠0)).trans pn,hn.2.ne'⟩⟩,
    pow_dvd_pow _ ((pp.pow_dvd_iff_le_factorization hn.2.ne').mp pn)⟩

end SquareRootTable

/- Exact downward bounds at ten small prime bases. Each node and all
factors of its shift are independently certified by the Lean kernel. -/
namespace SquareRootTable
open SquareAscent

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_191 : Nat.Prime 191 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_401 : Nat.Prime 401 := by norm_num
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_499 : Nat.Prime 499 := by norm_num
private theorem prime_509 : Nat.Prime 509 := by norm_num
private theorem prime_521 : Nat.Prime 521 := by norm_num
private theorem prime_523 : Nat.Prime 523 := by norm_num
private theorem prime_547 : Nat.Prime 547 := by norm_num
private theorem prime_557 : Nat.Prime 557 := by norm_num
private theorem prime_563 : Nat.Prime 563 := by norm_num
private theorem prime_571 : Nat.Prime 571 := by norm_num
private theorem prime_601 : Nat.Prime 601 := by norm_num
private theorem prime_617 : Nat.Prime 617 := by norm_num
private theorem prime_641 : Nat.Prime 641 := by norm_num
private theorem prime_653 : Nat.Prime 653 := by norm_num
private theorem prime_661 : Nat.Prime 661 := by norm_num
private theorem prime_673 : Nat.Prime 673 := by norm_num
private theorem prime_683 : Nat.Prime 683 := by norm_num
private theorem prime_709 : Nat.Prime 709 := by norm_num
private theorem prime_743 : Nat.Prime 743 := by norm_num
private theorem prime_761 : Nat.Prime 761 := by norm_num
private theorem prime_769 : Nat.Prime 769 := by norm_num
private theorem prime_827 : Nat.Prime 827 := by norm_num
private theorem prime_829 : Nat.Prime 829 := by norm_num
private theorem prime_859 : Nat.Prime 859 := by norm_num
private theorem prime_911 : Nat.Prime 911 := by norm_num
private theorem prime_953 : Nat.Prime 953 := by norm_num
private theorem prime_967 : Nat.Prime 967 := by norm_num
private theorem prime_971 : Nat.Prime 971 := by norm_num
private theorem prime_1009 : Nat.Prime 1009 := by norm_num
private theorem prime_1013 : Nat.Prime 1013 := by norm_num
private theorem prime_1069 : Nat.Prime 1069 := by norm_num
private theorem prime_1097 : Nat.Prime 1097 := by norm_num
private theorem prime_1117 : Nat.Prime 1117 := by norm_num
private theorem prime_1129 : Nat.Prime 1129 := by norm_num
private theorem prime_1171 : Nat.Prime 1171 := by norm_num
private theorem prime_1201 : Nat.Prime 1201 := by norm_num
private theorem prime_1321 : Nat.Prime 1321 := by norm_num
private theorem prime_1361 : Nat.Prime 1361 := by norm_num
private theorem prime_1429 : Nat.Prime 1429 := by norm_num
private theorem prime_1447 : Nat.Prime 1447 := by norm_num
private theorem prime_1549 : Nat.Prime 1549 := by norm_num
private theorem prime_1613 : Nat.Prime 1613 := by norm_num
private theorem prime_1627 : Nat.Prime 1627 := by norm_num
private theorem prime_1637 : Nat.Prime 1637 := by norm_num
private theorem prime_1657 : Nat.Prime 1657 := by norm_num
private theorem prime_1777 : Nat.Prime 1777 := by norm_num
private theorem prime_1913 : Nat.Prime 1913 := by norm_num
private theorem prime_1999 : Nat.Prime 1999 := by norm_num
private theorem prime_2081 : Nat.Prime 2081 := by norm_num
private theorem prime_2113 : Nat.Prime 2113 := by norm_num
private theorem prime_2203 : Nat.Prime 2203 := by norm_num
private theorem prime_2237 : Nat.Prime 2237 := by norm_num
private theorem prime_2243 : Nat.Prime 2243 := by norm_num
private theorem prime_2251 : Nat.Prime 2251 := by norm_num
private theorem prime_2411 : Nat.Prime 2411 := by norm_num
private theorem prime_2467 : Nat.Prime 2467 := by norm_num
private theorem prime_2731 : Nat.Prime 2731 := by norm_num
private theorem prime_2767 : Nat.Prime 2767 := by norm_num
private theorem prime_2791 : Nat.Prime 2791 := by norm_num
private theorem prime_2833 : Nat.Prime 2833 := by norm_num
private theorem prime_2857 : Nat.Prime 2857 := by norm_num
private theorem prime_2887 : Nat.Prime 2887 := by norm_num
private theorem prime_2971 : Nat.Prime 2971 := by norm_num
private theorem prime_3067 : Nat.Prime 3067 := by norm_num
private theorem prime_3391 : Nat.Prime 3391 := by norm_num
private theorem prime_3583 : Nat.Prime 3583 := by norm_num
private theorem prime_3637 : Nat.Prime 3637 := by norm_num
private theorem prime_3833 : Nat.Prime 3833 := by norm_num
private theorem prime_3917 : Nat.Prime 3917 := by norm_num
private theorem prime_4051 : Nat.Prime 4051 := by norm_num
private theorem prime_4933 : Nat.Prime 4933 := by norm_num
private theorem prime_5153 : Nat.Prime 5153 := by norm_num
private theorem prime_5167 : Nat.Prime 5167 := by norm_num
private theorem prime_5281 : Nat.Prime 5281 := by norm_num
private theorem prime_5419 : Nat.Prime 5419 := by norm_num
private theorem prime_5581 : Nat.Prime 5581 := by norm_num
private theorem prime_5749 : Nat.Prime 5749 := by norm_num
private theorem prime_5801 : Nat.Prime 5801 := by norm_num
private theorem prime_6529 : Nat.Prime 6529 := by norm_num
private theorem prime_7321 : Nat.Prime 7321 := by norm_num
private theorem prime_8101 : Nat.Prime 8101 := by norm_num
private theorem prime_8191 : Nat.Prime 8191 := by norm_num
private theorem prime_8269 : Nat.Prime 8269 := by norm_num
private theorem prime_8387 : Nat.Prime 8387 := by norm_num
private theorem prime_8501 : Nat.Prime 8501 := by norm_num
private theorem prime_8681 : Nat.Prime 8681 := by norm_num
private theorem prime_8707 : Nat.Prime 8707 := by norm_num
private theorem prime_9161 : Nat.Prime 9161 := by norm_num
private theorem prime_9293 : Nat.Prime 9293 := by norm_num
private theorem prime_9967 : Nat.Prime 9967 := by norm_num
private theorem prime_10039 : Nat.Prime 10039 := by norm_num
private theorem prime_10429 : Nat.Prime 10429 := by norm_num
private theorem prime_11093 : Nat.Prime 11093 := by norm_num
private theorem prime_11489 : Nat.Prime 11489 := by norm_num
private theorem prime_11939 : Nat.Prime 11939 := by norm_num
private theorem prime_12239 : Nat.Prime 12239 := by norm_num
private theorem prime_13159 : Nat.Prime 13159 := by norm_num
private theorem prime_13421 : Nat.Prime 13421 := by norm_num
private theorem prime_13709 : Nat.Prime 13709 := by norm_num
private theorem prime_14197 : Nat.Prime 14197 := by norm_num
private theorem prime_14281 : Nat.Prime 14281 := by norm_num
private theorem prime_14303 : Nat.Prime 14303 := by norm_num
private theorem prime_14449 : Nat.Prime 14449 := by norm_num
private theorem prime_15271 : Nat.Prime 15271 := by norm_num
private theorem prime_15391 : Nat.Prime 15391 := by norm_num
private theorem prime_17449 : Nat.Prime 17449 := by norm_num
private theorem prime_17657 : Nat.Prime 17657 := by norm_num
private theorem prime_18401 : Nat.Prime 18401 := by norm_num
private theorem prime_19333 : Nat.Prime 19333 := by norm_num
private theorem prime_20809 : Nat.Prime 20809 := by norm_num
private theorem prime_20857 : Nat.Prime 20857 := by norm_num
private theorem prime_20897 : Nat.Prime 20897 := by norm_num
private theorem prime_21803 : Nat.Prime 21803 := by norm_num
private theorem prime_21821 : Nat.Prime 21821 := by norm_num
private theorem prime_22079 : Nat.Prime 22079 := by norm_num
private theorem prime_26317 : Nat.Prime 26317 := by norm_num
private theorem prime_27127 : Nat.Prime 27127 := by norm_num
private theorem prime_27919 : Nat.Prime 27919 := by norm_num
private theorem prime_28393 : Nat.Prime 28393 := by norm_num
private theorem prime_29327 : Nat.Prime 29327 := by norm_num
private theorem prime_30269 : Nat.Prime 30269 := by norm_num
private theorem prime_30781 : Nat.Prime 30781 := by norm_num
private theorem prime_30841 : Nat.Prime 30841 := by norm_num
private theorem prime_34607 : Nat.Prime 34607 := by norm_num
private theorem prime_37171 : Nat.Prime 37171 := by norm_num
private theorem prime_38737 : Nat.Prime 38737 := by norm_num
private theorem prime_41617 : Nat.Prime 41617 := by norm_num
private theorem prime_41761 : Nat.Prime 41761 := by norm_num
private theorem prime_43331 : Nat.Prime 43331 := by norm_num
private theorem prime_43691 : Nat.Prime 43691 := by norm_num
private theorem prime_44371 : Nat.Prime 44371 := by norm_num
private theorem prime_48479 : Nat.Prime 48479 := by norm_num
private theorem prime_49477 : Nat.Prime 49477 := by norm_num
private theorem prime_49481 : Nat.Prime 49481 := by norm_num
private theorem prime_49939 : Nat.Prime 49939 := by norm_num
private theorem prime_55837 : Nat.Prime 55837 := by norm_num
private theorem prime_61561 : Nat.Prime 61561 := by norm_num
private theorem prime_61681 : Nat.Prime 61681 := by norm_num
private theorem prime_65537 : Nat.Prime 65537 := by norm_num
private theorem prime_66467 : Nat.Prime 66467 := by norm_num
private theorem prime_67759 : Nat.Prime 67759 := by norm_num
private theorem prime_75641 : Nat.Prime 75641 := by norm_num
private theorem prime_83233 : Nat.Prime 83233 := by norm_num
private theorem prime_86171 : Nat.Prime 86171 := by norm_num
private theorem prime_87211 : Nat.Prime 87211 := by norm_num
private theorem prime_99877 : Nat.Prime 99877 := by norm_num
private theorem prime_107449 : Nat.Prime 107449 := by norm_num
private theorem prime_115903 : Nat.Prime 115903 := by norm_num
private theorem prime_116131 : Nat.Prime 116131 := by norm_num
private theorem prime_117307 : Nat.Prime 117307 := by norm_num
private theorem prime_123121 : Nat.Prime 123121 := by norm_num
private theorem prime_137089 : Nat.Prime 137089 := by norm_num
private theorem prime_139537 : Nat.Prime 139537 := by norm_num
private theorem prime_139921 : Nat.Prime 139921 := by norm_num
private theorem prime_169553 : Nat.Prime 169553 := by norm_num
private theorem prime_174763 : Nat.Prime 174763 := by norm_num
private theorem prime_175949 : Nat.Prime 175949 := by norm_num
private theorem prime_246241 : Nat.Prime 246241 := by norm_num
private theorem prime_252283 : Nat.Prime 252283 := by norm_num
private theorem prime_262657 : Nat.Prime 262657 := by norm_num
private theorem prime_268501 : Nat.Prime 268501 := by norm_num
private theorem prime_274177 : Nat.Prime 274177 := by norm_num
private theorem prime_279073 : Nat.Prime 279073 := by norm_num
private theorem prime_335021 : Nat.Prime 335021 := by norm_num
private theorem prime_353641 : Nat.Prime 353641 := by norm_num
private theorem prime_384773 : Nat.Prime 384773 := by norm_num
private theorem prime_453823 : Nat.Prime 453823 := by norm_num
private theorem prime_525313 : Nat.Prime 525313 := by norm_num
private theorem prime_660071 : Nat.Prime 660071 := by norm_num
private theorem prime_664669 : Nat.Prime 664669 := by norm_num
private theorem prime_699053 : Nat.Prime 699053 := by norm_num
private theorem prime_807997 : Nat.Prime 807997 := by norm_num
private theorem prime_858001 : Nat.Prime 858001 := by norm_num
private theorem prime_920753 : Nat.Prime 920753 := by norm_num
private theorem prime_1329337 : Nat.Prime 1329337 := by norm_num
private theorem prime_1623931 : Nat.Prime 1623931 := by norm_num
private theorem prime_1863581 : Nat.Prime 1863581 := by norm_num
private theorem prime_1908451 : Nat.Prime 1908451 := by norm_num
private theorem prime_2796203 : Nat.Prime 2796203 := by norm_num
private theorem prime_2991673 : Nat.Prime 2991673 := by norm_num
private theorem prime_2998279 : Nat.Prime 2998279 := by norm_num
private theorem prime_3033169 : Nat.Prime 3033169 := by norm_num
private theorem prime_3350209 : Nat.Prime 3350209 := by norm_num

private theorem prime_6700417 : Nat.Prime 6700417 := by
  refine lucas_primality 6700417 (5 : ZMod 6700417) ?_ (fun p hp hd => ?_)
  · rw [show 6700417-1=6700416 by decide]
    reduce_mod_char
  · have decomp : 6700417-1=([2^7, 3^1, 17449^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6700417-1)/2=3350208 by decide]
      have val : (5 : ZMod 6700417)^3350208=6700416 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6700417-1)/3=2233472 by decide]
      have val : (5 : ZMod 6700417)^2233472=660974 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_17449).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6700417-1)/17449=384 by decide]
      have val : (5 : ZMod 6700417)^384=1909498 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_10589741 : Nat.Prime 10589741 := by
  refine lucas_primality 10589741 (2 : ZMod 10589741) ?_ (fun p hp hd => ?_)
  · rw [show 10589741-1=10589740 by decide]
    reduce_mod_char
  · have decomp : 10589741-1=([2^2, 5^1, 7^1, 75641^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (10589741-1)/2=5294870 by decide]
      have val : (2 : ZMod 10589741)^5294870=10589740 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (10589741-1)/5=2117948 by decide]
      have val : (2 : ZMod 10589741)^2117948=3033338 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (10589741-1)/7=1512820 by decide]
      have val : (2 : ZMod 10589741)^1512820=6110396 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_75641).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (10589741-1)/75641=140 by decide]
      have val : (2 : ZMod 10589741)^140=5207024 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_15790321 : Nat.Prime 15790321 := by
  refine lucas_primality 15790321 (19 : ZMod 15790321) ?_ (fun p hp hd => ?_)
  · rw [show 15790321-1=15790320 by decide]
    reduce_mod_char
  · have decomp : 15790321-1=([2^4, 3^2, 5^1, 7^1, 13^1, 241^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (15790321-1)/2=7895160 by decide]
      have val : (19 : ZMod 15790321)^7895160=15790320 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (15790321-1)/3=5263440 by decide]
      have val : (19 : ZMod 15790321)^5263440=14592969 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (15790321-1)/5=3158064 by decide]
      have val : (19 : ZMod 15790321)^3158064=3519670 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (15790321-1)/7=2255760 by decide]
      have val : (19 : ZMod 15790321)^2255760=15790305 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (15790321-1)/13=1214640 by decide]
      have val : (19 : ZMod 15790321)^1214640=10370675 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_241).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (15790321-1)/241=65520 by decide]
      have val : (19 : ZMod 15790321)^65520=2608812 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_18837001 : Nat.Prime 18837001 := by
  refine lucas_primality 18837001 (19 : ZMod 18837001) ?_ (fun p hp hd => ?_)
  · rw [show 18837001-1=18837000 by decide]
    reduce_mod_char
  · have decomp : 18837001-1=([2^3, 3^2, 5^3, 7^1, 13^1, 23^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (18837001-1)/2=9418500 by decide]
      have val : (19 : ZMod 18837001)^9418500=18837000 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (18837001-1)/3=6279000 by decide]
      have val : (19 : ZMod 18837001)^6279000=18804233 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (18837001-1)/5=3767400 by decide]
      have val : (19 : ZMod 18837001)^3767400=2097088 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (18837001-1)/7=2691000 by decide]
      have val : (19 : ZMod 18837001)^2691000=7520427 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (18837001-1)/13=1449000 by decide]
      have val : (19 : ZMod 18837001)^1449000=10376082 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_23).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (18837001-1)/23=819000 by decide]
      have val : (19 : ZMod 18837001)^819000=13212079 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_20610217 : Nat.Prime 20610217 := by
  refine lucas_primality 20610217 (5 : ZMod 20610217) ?_ (fun p hp hd => ?_)
  · rw [show 20610217-1=20610216 by decide]
    reduce_mod_char
  · have decomp : 20610217-1=([2^3, 3^2, 11^1, 53^1, 491^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (20610217-1)/2=10305108 by decide]
      have val : (5 : ZMod 20610217)^10305108=20610216 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (20610217-1)/3=6870072 by decide]
      have val : (5 : ZMod 20610217)^6870072=13888330 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (20610217-1)/11=1873656 by decide]
      have val : (5 : ZMod 20610217)^1873656=4682793 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_53).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (20610217-1)/53=388872 by decide]
      have val : (5 : ZMod 20610217)^388872=4227779 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_491).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (20610217-1)/491=41976 by decide]
      have val : (5 : ZMod 20610217)^41976=3872832 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_22253377 : Nat.Prime 22253377 := by
  refine lucas_primality 22253377 (5 : ZMod 22253377) ?_ (fun p hp hd => ?_)
  · rw [show 22253377-1=22253376 by decide]
    reduce_mod_char
  · have decomp : 22253377-1=([2^6, 3^1, 115903^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (22253377-1)/2=11126688 by decide]
      have val : (5 : ZMod 22253377)^11126688=22253376 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (22253377-1)/3=7417792 by decide]
      have val : (5 : ZMod 22253377)^7417792=65535 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_115903).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (22253377-1)/115903=192 by decide]
      have val : (5 : ZMod 22253377)^192=5657811 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_22366891 : Nat.Prime 22366891 := by
  refine lucas_primality 22366891 (3 : ZMod 22366891) ?_ (fun p hp hd => ?_)
  · rw [show 22366891-1=22366890 by decide]
    reduce_mod_char
  · have decomp : 22366891-1=([2^1, 3^2, 5^1, 7^1, 13^1, 2731^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (22366891-1)/2=11183445 by decide]
      have val : (3 : ZMod 22366891)^11183445=22366890 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (22366891-1)/3=7455630 by decide]
      have val : (3 : ZMod 22366891)^7455630=8191 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (22366891-1)/5=4473378 by decide]
      have val : (3 : ZMod 22366891)^4473378=22157401 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (22366891-1)/7=3195270 by decide]
      have val : (3 : ZMod 22366891)^3195270=13852865 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (22366891-1)/13=1720530 by decide]
      have val : (3 : ZMod 22366891)^1720530=20269739 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2731).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (22366891-1)/2731=8190 by decide]
      have val : (3 : ZMod 22366891)^8190=10132425 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_22623917 : Nat.Prime 22623917 := by
  refine lucas_primality 22623917 (2 : ZMod 22623917) ?_ (fun p hp hd => ?_)
  · rw [show 22623917-1=22623916 by decide]
    reduce_mod_char
  · have decomp : 22623917-1=([2^2, 7^1, 807997^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (22623917-1)/2=11311958 by decide]
      have val : (2 : ZMod 22623917)^11311958=22623916 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (22623917-1)/7=3231988 by decide]
      have val : (2 : ZMod 22623917)^3231988=21547589 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_807997).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (22623917-1)/807997=28 by decide]
      have val : (2 : ZMod 22623917)^28=19572369 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_25781083 : Nat.Prime 25781083 := by
  refine lucas_primality 25781083 (5 : ZMod 25781083) ?_ (fun p hp hd => ?_)
  · rw [show 25781083-1=25781082 by decide]
    reduce_mod_char
  · have decomp : 25781083-1=([2^1, 3^1, 37^1, 116131^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (25781083-1)/2=12890541 by decide]
      have val : (5 : ZMod 25781083)^12890541=25781082 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (25781083-1)/3=8593694 by decide]
      have val : (5 : ZMod 25781083)^8593694=5157975 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_37).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (25781083-1)/37=696786 by decide]
      have val : (5 : ZMod 25781083)^696786=1024 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_116131).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (25781083-1)/116131=222 by decide]
      have val : (5 : ZMod 25781083)^222=10221734 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_48912491 : Nat.Prime 48912491 := by
  refine lucas_primality 48912491 (10 : ZMod 48912491) ?_ (fun p hp hd => ?_)
  · rw [show 48912491-1=48912490 by decide]
    reduce_mod_char
  · have decomp : 48912491-1=([2^1, 5^1, 11^1, 23^1, 19333^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (48912491-1)/2=24456245 by decide]
      have val : (10 : ZMod 48912491)^24456245=48912490 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (48912491-1)/5=9782498 by decide]
      have val : (10 : ZMod 48912491)^9782498=26056410 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (48912491-1)/11=4446590 by decide]
      have val : (10 : ZMod 48912491)^4446590=15358059 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_23).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (48912491-1)/23=2126630 by decide]
      have val : (10 : ZMod 48912491)^2126630=19891495 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_19333).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (48912491-1)/19333=2530 by decide]
      have val : (10 : ZMod 48912491)^2530=23460277 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_67254877 : Nat.Prime 67254877 := by
  refine lucas_primality 67254877 (2 : ZMod 67254877) ?_ (fun p hp hd => ?_)
  · rw [show 67254877-1=67254876 by decide]
    reduce_mod_char
  · have decomp : 67254877-1=([2^2, 3^2, 13^1, 131^1, 1097^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (67254877-1)/2=33627438 by decide]
      have val : (2 : ZMod 67254877)^33627438=67254876 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (67254877-1)/3=22418292 by decide]
      have val : (2 : ZMod 67254877)^22418292=32183595 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (67254877-1)/13=5173452 by decide]
      have val : (2 : ZMod 67254877)^5173452=19873645 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_131).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (67254877-1)/131=513396 by decide]
      have val : (2 : ZMod 67254877)^513396=18959693 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1097).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (67254877-1)/1097=61308 by decide]
      have val : (2 : ZMod 67254877)^61308=36918246 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_107367629 : Nat.Prime 107367629 := by
  refine lucas_primality 107367629 (3 : ZMod 107367629) ?_ (fun p hp hd => ?_)
  · rw [show 107367629-1=107367628 by decide]
    reduce_mod_char
  · have decomp : 107367629-1=([2^2, 29^1, 113^1, 8191^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (107367629-1)/2=53683814 by decide]
      have val : (3 : ZMod 107367629)^53683814=107367628 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (107367629-1)/29=3702332 by decide]
      have val : (3 : ZMod 107367629)^3702332=105270605 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_113).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (107367629-1)/113=950156 by decide]
      have val : (3 : ZMod 107367629)^950156=85379517 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_8191).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (107367629-1)/8191=13108 by decide]
      have val : (3 : ZMod 107367629)^13108=97781882 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_160465489 : Nat.Prime 160465489 := by
  refine lucas_primality 160465489 (17 : ZMod 160465489) ?_ (fun p hp hd => ?_)
  · rw [show 160465489-1=160465488 by decide]
    reduce_mod_char
  · have decomp : 160465489-1=([2^4, 3^1, 19^1, 175949^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (160465489-1)/2=80232744 by decide]
      have val : (17 : ZMod 160465489)^80232744=160465488 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (160465489-1)/3=53488496 by decide]
      have val : (17 : ZMod 160465489)^53488496=159941201 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (160465489-1)/19=8445552 by decide]
      have val : (17 : ZMod 160465489)^8445552=40247444 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_175949).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (160465489-1)/175949=912 by decide]
      have val : (17 : ZMod 160465489)^912=62510582 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_207376571 : Nat.Prime 207376571 := by
  refine lucas_primality 207376571 (2 : ZMod 207376571) ?_ (fun p hp hd => ?_)
  · rw [show 207376571-1=207376570 by decide]
    reduce_mod_char
  · have decomp : 207376571-1=([2^1, 5^1, 193^1, 107449^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (207376571-1)/2=103688285 by decide]
      have val : (2 : ZMod 207376571)^103688285=207376570 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (207376571-1)/5=41475314 by decide]
      have val : (2 : ZMod 207376571)^41475314=49285457 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_193).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (207376571-1)/193=1074490 by decide]
      have val : (2 : ZMod 207376571)^1074490=199565961 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_107449).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (207376571-1)/107449=1930 by decide]
      have val : (2 : ZMod 207376571)^1930=56711290 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_242906129 : Nat.Prime 242906129 := by
  refine lucas_primality 242906129 (3 : ZMod 242906129) ?_ (fun p hp hd => ?_)
  · rw [show 242906129-1=242906128 by decide]
    reduce_mod_char
  · have decomp : 242906129-1=([2^4, 23^1, 660071^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (242906129-1)/2=121453064 by decide]
      have val : (3 : ZMod 242906129)^121453064=242906128 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_23).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (242906129-1)/23=10561136 by decide]
      have val : (3 : ZMod 242906129)^10561136=241836347 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_660071).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (242906129-1)/660071=368 by decide]
      have val : (3 : ZMod 242906129)^368=87607821 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_308761441 : Nat.Prime 308761441 := by
  refine lucas_primality 308761441 (17 : ZMod 308761441) ?_ (fun p hp hd => ?_)
  · rw [show 308761441-1=308761440 by decide]
    reduce_mod_char
  · have decomp : 308761441-1=([2^5, 3^1, 5^1, 13^1, 49481^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (308761441-1)/2=154380720 by decide]
      have val : (17 : ZMod 308761441)^154380720=308761440 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (308761441-1)/3=102920480 by decide]
      have val : (17 : ZMod 308761441)^102920480=282204286 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (308761441-1)/5=61752288 by decide]
      have val : (17 : ZMod 308761441)^61752288=35908262 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (308761441-1)/13=23750880 by decide]
      have val : (17 : ZMod 308761441)^23750880=308761425 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_49481).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (308761441-1)/49481=6240 by decide]
      have val : (17 : ZMod 308761441)^6240=241085963 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_536903681 : Nat.Prime 536903681 := by
  refine lucas_primality 536903681 (7 : ZMod 536903681) ?_ (fun p hp hd => ?_)
  · rw [show 536903681-1=536903680 by decide]
    reduce_mod_char
  · have decomp : 536903681-1=([2^15, 5^1, 29^1, 113^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (536903681-1)/2=268451840 by decide]
      have val : (7 : ZMod 536903681)^268451840=536903680 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (536903681-1)/5=107380736 by decide]
      have val : (7 : ZMod 536903681)^107380736=215678328 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (536903681-1)/29=18513920 by decide]
      have val : (7 : ZMod 536903681)^18513920=524320 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_113).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (536903681-1)/113=4751360 by decide]
      have val : (7 : ZMod 536903681)^4751360=318081945 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_715827883 : Nat.Prime 715827883 := by
  refine lucas_primality 715827883 (5 : ZMod 715827883) ?_ (fun p hp hd => ?_)
  · rw [show 715827883-1=715827882 by decide]
    reduce_mod_char
  · have decomp : 715827883-1=([2^1, 3^1, 7^1, 11^1, 31^1, 151^1, 331^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (715827883-1)/2=357913941 by decide]
      have val : (5 : ZMod 715827883)^357913941=715827882 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (715827883-1)/3=238609294 by decide]
      have val : (5 : ZMod 715827883)^238609294=151888732 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (715827883-1)/7=102261126 by decide]
      have val : (5 : ZMod 715827883)^102261126=131416656 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (715827883-1)/11=65075262 by decide]
      have val : (5 : ZMod 715827883)^65075262=423957234 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (715827883-1)/31=23091222 by decide]
      have val : (5 : ZMod 715827883)^23091222=4096 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_151).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (715827883-1)/151=4740582 by decide]
      have val : (5 : ZMod 715827883)^4740582=451339760 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_331).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (715827883-1)/331=2162622 by decide]
      have val : (5 : ZMod 715827883)^2162622=446444286 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_1221691517 : Nat.Prime 1221691517 := by
  refine lucas_primality 1221691517 (2 : ZMod 1221691517) ?_ (fun p hp hd => ?_)
  · rw [show 1221691517-1=1221691516 by decide]
    reduce_mod_char
  · have decomp : 1221691517-1=([2^2, 673^1, 453823^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1221691517-1)/2=610845758 by decide]
      have val : (2 : ZMod 1221691517)^610845758=1221691516 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_673).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1221691517-1)/673=1815292 by decide]
      have val : (2 : ZMod 1221691517)^1815292=1173629453 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_453823).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1221691517-1)/453823=2692 by decide]
      have val : (2 : ZMod 1221691517)^2692=256891420 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_1824726041 : Nat.Prime 1824726041 := by
  refine lucas_primality 1824726041 (3 : ZMod 1824726041) ?_ (fun p hp hd => ?_)
  · rw [show 1824726041-1=1824726040 by decide]
    reduce_mod_char
  · have decomp : 1824726041-1=([2^3, 5^1, 37^1, 59^1, 20897^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1824726041-1)/2=912363020 by decide]
      have val : (3 : ZMod 1824726041)^912363020=1824726040 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1824726041-1)/5=364945208 by decide]
      have val : (3 : ZMod 1824726041)^364945208=577375645 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_37).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1824726041-1)/37=49316920 by decide]
      have val : (3 : ZMod 1824726041)^49316920=1521567062 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_59).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1824726041-1)/59=30927560 by decide]
      have val : (3 : ZMod 1824726041)^30927560=1204613219 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_20897).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1824726041-1)/20897=87320 by decide]
      have val : (3 : ZMod 1824726041)^87320=195823316 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_2139127681 : Nat.Prime 2139127681 := by
  refine lucas_primality 2139127681 (14 : ZMod 2139127681) ?_ (fun p hp hd => ?_)
  · rw [show 2139127681-1=2139127680 by decide]
    reduce_mod_char
  · have decomp : 2139127681-1=([2^7, 3^1, 5^1, 17^1, 65537^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2139127681-1)/2=1069563840 by decide]
      have val : (14 : ZMod 2139127681)^1069563840=2139127680 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2139127681-1)/3=713042560 by decide]
      have val : (14 : ZMod 2139127681)^713042560=1280083319 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2139127681-1)/5=427825536 by decide]
      have val : (14 : ZMod 2139127681)^427825536=1177214020 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2139127681-1)/17=125831040 by decide]
      have val : (14 : ZMod 2139127681)^125831040=1566319278 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_65537).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2139127681-1)/65537=32640 by decide]
      have val : (14 : ZMod 2139127681)^32640=574960972 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_2931542417 : Nat.Prime 2931542417 := by
  refine lucas_primality 2931542417 (3 : ZMod 2931542417) ?_ (fun p hp hd => ?_)
  · rw [show 2931542417-1=2931542416 by decide]
    reduce_mod_char
  · have decomp : 2931542417-1=([2^4, 11^1, 1913^1, 8707^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2931542417-1)/2=1465771208 by decide]
      have val : (3 : ZMod 2931542417)^1465771208=2931542416 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2931542417-1)/11=266503856 by decide]
      have val : (3 : ZMod 2931542417)^266503856=1363424879 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1913).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2931542417-1)/1913=1532432 by decide]
      have val : (3 : ZMod 2931542417)^1532432=1273031522 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_8707).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2931542417-1)/8707=336688 by decide]
      have val : (3 : ZMod 2931542417)^336688=1179572524 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_4278255361 : Nat.Prime 4278255361 := by
  refine lucas_primality 4278255361 (23 : ZMod 4278255361) ?_ (fun p hp hd => ?_)
  · rw [show 4278255361-1=4278255360 by decide]
    reduce_mod_char
  · have decomp : 4278255361-1=([2^8, 3^1, 5^1, 17^1, 65537^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4278255361-1)/2=2139127680 by decide]
      have val : (23 : ZMod 4278255361)^2139127680=4278255360 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4278255361-1)/3=1426085120 by decide]
      have val : (23 : ZMod 4278255361)^1426085120=265752886 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4278255361-1)/5=855651072 by decide]
      have val : (23 : ZMod 4278255361)^855651072=65536 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4278255361-1)/17=251662080 by decide]
      have val : (23 : ZMod 4278255361)^251662080=2887654611 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_65537).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4278255361-1)/65537=65280 by decide]
      have val : (23 : ZMod 4278255361)^65280=1936053211 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_4534247741 : Nat.Prime 4534247741 := by
  refine lucas_primality 4534247741 (3 : ZMod 4534247741) ?_ (fun p hp hd => ?_)
  · rw [show 4534247741-1=4534247740 by decide]
    reduce_mod_char
  · have decomp : 4534247741-1=([2^2, 5^1, 11^1, 20610217^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4534247741-1)/2=2267123870 by decide]
      have val : (3 : ZMod 4534247741)^2267123870=4534247740 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4534247741-1)/5=906849548 by decide]
      have val : (3 : ZMod 4534247741)^906849548=751274297 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4534247741-1)/11=412204340 by decide]
      have val : (3 : ZMod 4534247741)^412204340=3739755697 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_20610217).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4534247741-1)/20610217=220 by decide]
      have val : (3 : ZMod 4534247741)^220=1323332922 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_4562284561 : Nat.Prime 4562284561 := by
  refine lucas_primality 4562284561 (11 : ZMod 4562284561) ?_ (fun p hp hd => ?_)
  · rw [show 4562284561-1=4562284560 by decide]
    reduce_mod_char
  · have decomp : 4562284561-1=([2^4, 3^1, 5^1, 17^1, 19^1, 229^1, 257^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4562284561-1)/2=2281142280 by decide]
      have val : (11 : ZMod 4562284561)^2281142280=4562284560 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4562284561-1)/3=1520761520 by decide]
      have val : (11 : ZMod 4562284561)^1520761520=1048575 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4562284561-1)/5=912456912 by decide]
      have val : (11 : ZMod 4562284561)^912456912=16777216 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4562284561-1)/17=268369680 by decide]
      have val : (11 : ZMod 4562284561)^268369680=3671326187 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4562284561-1)/19=240120240 by decide]
      have val : (11 : ZMod 4562284561)^240120240=288204359 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_229).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4562284561-1)/229=19922640 by decide]
      have val : (11 : ZMod 4562284561)^19922640=524024722 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_257).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4562284561-1)/257=17752080 by decide]
      have val : (11 : ZMod 4562284561)^17752080=1791435887 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_8831418697 : Nat.Prime 8831418697 := by
  refine lucas_primality 8831418697 (15 : ZMod 8831418697) ?_ (fun p hp hd => ?_)
  · rw [show 8831418697-1=8831418696 by decide]
    reduce_mod_char
  · have decomp : 8831418697-1=([2^3, 3^2, 41^1, 2991673^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (8831418697-1)/2=4415709348 by decide]
      have val : (15 : ZMod 8831418697)^4415709348=8831418696 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (8831418697-1)/3=2943806232 by decide]
      have val : (15 : ZMod 8831418697)^2943806232=5431831338 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (8831418697-1)/41=215400456 by decide]
      have val : (15 : ZMod 8831418697)^215400456=8831287625 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2991673).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (8831418697-1)/2991673=2952 by decide]
      have val : (15 : ZMod 8831418697)^2952=2310795530 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_9068495483 : Nat.Prime 9068495483 := by
  refine lucas_primality 9068495483 (2 : ZMod 9068495483) ?_ (fun p hp hd => ?_)
  · rw [show 9068495483-1=9068495482 by decide]
    reduce_mod_char
  · have decomp : 9068495483-1=([2^1, 4534247741^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (9068495483-1)/2=4534247741 by decide]
      have val : (2 : ZMod 9068495483)^4534247741=9068495482 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_4534247741).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (9068495483-1)/4534247741=2 by decide]
      have val : (2 : ZMod 9068495483)^2=4 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_54410972897 : Nat.Prime 54410972897 := by
  refine lucas_primality 54410972897 (3 : ZMod 54410972897) ?_ (fun p hp hd => ?_)
  · rw [show 54410972897-1=54410972896 by decide]
    reduce_mod_char
  · have decomp : 54410972897-1=([2^5, 7^1, 242906129^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (54410972897-1)/2=27205486448 by decide]
      have val : (3 : ZMod 54410972897)^27205486448=54410972896 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (54410972897-1)/7=7772996128 by decide]
      have val : (3 : ZMod 54410972897)^7772996128=7013914475 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_242906129).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (54410972897-1)/242906129=224 by decide]
      have val : (3 : ZMod 54410972897)^224=33130311057 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_77158673929 : Nat.Prime 77158673929 := by
  refine lucas_primality 77158673929 (11 : ZMod 77158673929) ?_ (fun p hp hd => ?_)
  · rw [show 77158673929-1=77158673928 by decide]
    reduce_mod_char
  · have decomp : 77158673929-1=([2^3, 3^3, 7^1, 73^1, 699053^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (77158673929-1)/2=38579336964 by decide]
      have val : (11 : ZMod 77158673929)^38579336964=77158673928 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (77158673929-1)/3=25719557976 by decide]
      have val : (11 : ZMod 77158673929)^25719557976=2097151 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (77158673929-1)/7=11022667704 by decide]
      have val : (11 : ZMod 77158673929)^11022667704=8589930496 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_73).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (77158673929-1)/73=1056968136 by decide]
      have val : (11 : ZMod 77158673929)^1056968136=73884964140 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_699053).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (77158673929-1)/699053=110376 by decide]
      have val : (11 : ZMod 77158673929)^110376=43682531219 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_165768537521 : Nat.Prime 165768537521 := by
  refine lucas_primality 165768537521 (3 : ZMod 165768537521) ?_ (fun p hp hd => ?_)
  · rw [show 165768537521-1=165768537520 by decide]
    reduce_mod_char
  · have decomp : 165768537521-1=([2^4, 5^1, 47^1, 2887^1, 15271^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (165768537521-1)/2=82884268760 by decide]
      have val : (3 : ZMod 165768537521)^82884268760=165768537520 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (165768537521-1)/5=33153707504 by decide]
      have val : (3 : ZMod 165768537521)^33153707504=68616265392 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_47).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (165768537521-1)/47=3526990160 by decide]
      have val : (3 : ZMod 165768537521)^3526990160=165734983089 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2887).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (165768537521-1)/2887=57418960 by decide]
      have val : (3 : ZMod 165768537521)^57418960=6910349427 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_15271).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (165768537521-1)/15271=10855120 by decide]
      have val : (3 : ZMod 165768537521)^10855120=78255376458 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_1275445943747 : Nat.Prime 1275445943747 := by
  refine lucas_primality 1275445943747 (2 : ZMod 1275445943747) ?_ (fun p hp hd => ?_)
  · rw [show 1275445943747-1=1275445943746 by decide]
    reduce_mod_char
  · have decomp : 1275445943747-1=([2^1, 13^1, 227^1, 12239^1, 17657^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1275445943747-1)/2=637722971873 by decide]
      have val : (2 : ZMod 1275445943747)^637722971873=1275445943746 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1275445943747-1)/13=98111226442 by decide]
      have val : (2 : ZMod 1275445943747)^98111226442=315239952175 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_227).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1275445943747-1)/227=5618704598 by decide]
      have val : (2 : ZMod 1275445943747)^5618704598=537351048113 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_12239).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1275445943747-1)/12239=104211614 by decide]
      have val : (2 : ZMod 1275445943747)^104211614=804237427832 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_17657).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1275445943747-1)/17657=72234578 by decide]
      have val : (2 : ZMod 1275445943747)^72234578=1261028853167 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_2932031007403 : Nat.Prime 2932031007403 := by
  refine lucas_primality 2932031007403 (3 : ZMod 2932031007403) ?_ (fun p hp hd => ?_)
  · rw [show 2932031007403-1=2932031007402 by decide]
    reduce_mod_char
  · have decomp : 2932031007403-1=([2^1, 3^1, 7^2, 43^1, 127^1, 337^1, 5419^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2932031007403-1)/2=1466015503701 by decide]
      have val : (3 : ZMod 2932031007403)^1466015503701=2932031007402 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2932031007403-1)/3=977343669134 by decide]
      have val : (3 : ZMod 2932031007403)^977343669134=1616581872411 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2932031007403-1)/7=418861572486 by decide]
      have val : (3 : ZMod 2932031007403)^418861572486=622869028911 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_43).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2932031007403-1)/43=68186767614 by decide]
      have val : (3 : ZMod 2932031007403)^68186767614=2931494136491 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_127).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2932031007403-1)/127=23086858326 by decide]
      have val : (3 : ZMod 2932031007403)^23086858326=1610672779439 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_337).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2932031007403-1)/337=8700388746 by decide]
      have val : (3 : ZMod 2932031007403)^8700388746=1777987394008 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5419).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2932031007403-1)/5419=541064958 by decide]
      have val : (3 : ZMod 2932031007403)^541064958=2145654789947 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_4363953127297 : Nat.Prime 4363953127297 := by
  refine lucas_primality 4363953127297 (5 : ZMod 4363953127297) ?_ (fun p hp hd => ?_)
  · rw [show 4363953127297-1=4363953127296 by decide]
    reduce_mod_char
  · have decomp : 4363953127297-1=([2^7, 3^1, 7^2, 127^1, 337^1, 5419^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4363953127297-1)/2=2181976563648 by decide]
      have val : (5 : ZMod 4363953127297)^2181976563648=4363953127296 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4363953127297-1)/3=1454651042432 by decide]
      have val : (5 : ZMod 4363953127297)^1454651042432=3735730723197 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4363953127297-1)/7=623421875328 by decide]
      have val : (5 : ZMod 4363953127297)^623421875328=4329593388929 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_127).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4363953127297-1)/127=34361835648 by decide]
      have val : (5 : ZMod 4363953127297)^34361835648=741582913463 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_337).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4363953127297-1)/337=12949415808 by decide]
      have val : (5 : ZMod 4363953127297)^12949415808=551396850060 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5419).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (4363953127297-1)/5419=805305984 by decide]
      have val : (5 : ZMod 4363953127297)^805305984=603965658536 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_28059810762433 : Nat.Prime 28059810762433 := by
  refine lucas_primality 28059810762433 (5 : ZMod 28059810762433) ?_ (fun p hp hd => ?_)
  · rw [show 28059810762433-1=28059810762432 by decide]
    reduce_mod_char
  · have decomp : 28059810762433-1=([2^6, 3^1, 41^1, 53^1, 67254877^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (28059810762433-1)/2=14029905381216 by decide]
      have val : (5 : ZMod 28059810762433)^14029905381216=28059810762432 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (28059810762433-1)/3=9353270254144 by decide]
      have val : (5 : ZMod 28059810762433)^9353270254144=25962592041197 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (28059810762433-1)/41=684385628352 by decide]
      have val : (5 : ZMod 28059810762433)^684385628352=2428815610770 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_53).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (28059810762433-1)/53=529430391744 by decide]
      have val : (5 : ZMod 28059810762433)^529430391744=28059810762305 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_67254877).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (28059810762433-1)/67254877=417216 by decide]
      have val : (5 : ZMod 28059810762433)^417216=27349741008203 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun p hp hd => ?_)
  · rw [show 67280421310721-1=67280421310720 by decide]
    reduce_mod_char
  · have decomp : 67280421310721-1=([2^8, 5^1, 47^1, 373^1, 2998279^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (67280421310721-1)/2=33640210655360 by decide]
      have val : (3 : ZMod 67280421310721)^33640210655360=67280421310720 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (67280421310721-1)/5=13456084262144 by decide]
      have val : (3 : ZMod 67280421310721)^13456084262144=8348471219631 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_47).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (67280421310721-1)/47=1431498325760 by decide]
      have val : (3 : ZMod 67280421310721)^1431498325760=29801263682154 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_373).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (67280421310721-1)/373=180376464640 by decide]
      have val : (3 : ZMod 67280421310721)^180376464640=65541179653181 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2998279).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (67280421310721-1)/2998279=22439680 by decide]
      have val : (3 : ZMod 67280421310721)^22439680=61150258807256 := by reduce_mod_char
      rw [val]
      decide

private theorem prime_768614336404564651 : Nat.Prime 768614336404564651 := by
  refine lucas_primality 768614336404564651 (3 : ZMod 768614336404564651) ?_ (fun p hp hd => ?_)
  · rw [show 768614336404564651-1=768614336404564650 by decide]
    reduce_mod_char
  · have decomp : 768614336404564651-1=([2^1, 3^1, 5^2, 7^1, 11^1, 13^1, 31^1, 41^1, 61^1, 151^1, 331^1, 1321^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (768614336404564651-1)/2=384307168202282325 by decide]
      have val : (3 : ZMod 768614336404564651)^384307168202282325=768614336404564650 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (768614336404564651-1)/3=256204778801521550 by decide]
      have val : (3 : ZMod 768614336404564651)^256204778801521550=243065045915817725 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (768614336404564651-1)/5=153722867280912930 by decide]
      have val : (3 : ZMod 768614336404564651)^153722867280912930=754529885435533861 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (768614336404564651-1)/7=109802048057794950 by decide]
      have val : (3 : ZMod 768614336404564651)^109802048057794950=3782361620868430 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (768614336404564651-1)/11=69874030582233150 by decide]
      have val : (3 : ZMod 768614336404564651)^69874030582233150=258177292182522579 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (768614336404564651-1)/13=59124179723428050 by decide]
      have val : (3 : ZMod 768614336404564651)^59124179723428050=89030510150922805 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (768614336404564651-1)/31=24794010851760150 by decide]
      have val : (3 : ZMod 768614336404564651)^24794010851760150=478446363355159889 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (768614336404564651-1)/41=18746691131818650 by decide]
      have val : (3 : ZMod 768614336404564651)^18746691131818650=16212047901619696 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_61).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (768614336404564651-1)/61=12600235023025650 by decide]
      have val : (3 : ZMod 768614336404564651)^12600235023025650=759607137149823659 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_151).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (768614336404564651-1)/151=5090161168242150 by decide]
      have val : (3 : ZMod 768614336404564651)^5090161168242150=273041510166617890 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_331).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (768614336404564651-1)/331=2322097693065150 by decide]
      have val : (3 : ZMod 768614336404564651)^2322097693065150=106391769181428972 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1321).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (768614336404564651-1)/1321=581842798186650 by decide]
      have val : (3 : ZMod 768614336404564651)^581842798186650=348054768387184126 := by reduce_mod_char
      rw [val]
      decide

private theorem good_3 {b : ℕ} (_hb : 0≤b) : Good b 3 := by
  change Good b (3^1)
  apply checkNode prime_3 (Or.inl rfl)
  change Factors (Good b) (2^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  exact one _

private theorem good_5 {b : ℕ} (_hb : 0≤b) : Good b 5 := by
  change Good b (5^1)
  apply checkNode prime_5 (Or.inl rfl)
  change Factors (Good b) (2^1*3)
  refine factor (P:=Good b) (e:=1) (w:=3) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  exact one _

private theorem good_7 {b : ℕ} (_hb : 0≤b) : Good b 7 := by
  change Good b (7^1)
  apply checkNode prime_7 (Or.inl rfl)
  change Factors (Good b) (2^3*1)
  refine factor (P:=Good b) (e:=3) (w:=1) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  exact one _

private theorem good_9 {b : ℕ} (hb : 3≤b) : Good b 9 := by
  change Good b (3^2)
  apply checkNode prime_3 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*5)
  refine factor (P:=Good b) (e:=1) (w:=5) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  exact one _

private theorem good_11 {b : ℕ} (_hb : 0≤b) : Good b 11 := by
  change Good b (11^1)
  apply checkNode prime_11 (Or.inl rfl)
  change Factors (Good b) (2^2*3)
  refine factor (P:=Good b) (e:=2) (w:=3) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  exact one _

private theorem good_13 {b : ℕ} (_hb : 0≤b) : Good b 13 := by
  change Good b (13^1)
  apply checkNode prime_13 (Or.inl rfl)
  change Factors (Good b) (2^1*7)
  refine factor (P:=Good b) (e:=1) (w:=7) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  exact one _

private theorem good_17 {b : ℕ} (hb : 3≤b) : Good b 17 := by
  change Good b (17^1)
  apply checkNode prime_17 (Or.inl rfl)
  change Factors (Good b) (2^1*9)
  refine factor (P:=Good b) (e:=1) (w:=9) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  exact one _

private theorem good_19 {b : ℕ} (_hb : 0≤b) : Good b 19 := by
  change Good b (19^1)
  apply checkNode prime_19 (Or.inl rfl)
  change Factors (Good b) (2^2*5)
  refine factor (P:=Good b) (e:=2) (w:=5) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  exact one _

private theorem good_23 {b : ℕ} (_hb : 0≤b) : Good b 23 := by
  change Good b (23^1)
  apply checkNode prime_23 (Or.inl rfl)
  change Factors (Good b) (2^3*3)
  refine factor (P:=Good b) (e:=3) (w:=3) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  exact one _

private theorem good_25 {b : ℕ} (hb : 5≤b) : Good b 25 := by
  change Good b (5^2)
  apply checkNode prime_5 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*13)
  refine factor (P:=Good b) (e:=1) (w:=13) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (13^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  exact one _

private theorem good_27 {b : ℕ} (hb : 3≤b) : Good b 27 := by
  change Good b (3^3)
  apply checkNode prime_3 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^2*7)
  refine factor (P:=Good b) (e:=2) (w:=7) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  exact one _

private theorem good_29 {b : ℕ} (_hb : 0≤b) : Good b 29 := by
  change Good b (29^1)
  apply checkNode prime_29 (Or.inl rfl)
  change Factors (Good b) (2^1*15)
  refine factor (P:=Good b) (e:=1) (w:=15) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*5)
  refine factor (P:=Good b) (e:=1) (w:=5) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (5^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  exact one _

private theorem good_31 {b : ℕ} (_hb : 0≤b) : Good b 31 := by
  change Good b (31^1)
  apply checkNode prime_31 (Or.inl rfl)
  change Factors (Good b) (2^5*1)
  refine factor (P:=Good b) (e:=5) (w:=1) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  exact one _

private theorem good_37 {b : ℕ} (_hb : 0≤b) : Good b 37 := by
  change Good b (37^1)
  apply checkNode prime_37 (Or.inl rfl)
  change Factors (Good b) (2^1*19)
  refine factor (P:=Good b) (e:=1) (w:=19) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (19^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  exact one _

private theorem good_41 {b : ℕ} (_hb : 0≤b) : Good b 41 := by
  change Good b (41^1)
  apply checkNode prime_41 (Or.inl rfl)
  change Factors (Good b) (2^1*21)
  refine factor (P:=Good b) (e:=1) (w:=21) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*7)
  refine factor (P:=Good b) (e:=1) (w:=7) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (7^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  exact one _

private theorem good_43 {b : ℕ} (_hb : 0≤b) : Good b 43 := by
  change Good b (43^1)
  apply checkNode prime_43 (Or.inl rfl)
  change Factors (Good b) (2^2*11)
  refine factor (P:=Good b) (e:=2) (w:=11) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (11^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  exact one _

private theorem good_47 {b : ℕ} (_hb : 0≤b) : Good b 47 := by
  change Good b (47^1)
  apply checkNode prime_47 (Or.inl rfl)
  change Factors (Good b) (2^4*3)
  refine factor (P:=Good b) (e:=4) (w:=3) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  exact one _

private theorem good_49 {b : ℕ} (hb : 7≤b) : Good b 49 := by
  change Good b (7^2)
  apply checkNode prime_7 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*25)
  refine factor (P:=Good b) (e:=1) (w:=25) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_25 (by omega)
  exact one _

private theorem good_53 {b : ℕ} (hb : 3≤b) : Good b 53 := by
  change Good b (53^1)
  apply checkNode prime_53 (Or.inl rfl)
  change Factors (Good b) (2^1*27)
  refine factor (P:=Good b) (e:=1) (w:=27) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^3*1)
  refine factor (P:=Good b) (e:=3) (w:=1) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_27 (by omega)
  exact one _

private theorem good_59 {b : ℕ} (_hb : 0≤b) : Good b 59 := by
  change Good b (59^1)
  apply checkNode prime_59 (Or.inl rfl)
  change Factors (Good b) (2^2*15)
  refine factor (P:=Good b) (e:=2) (w:=15) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*5)
  refine factor (P:=Good b) (e:=1) (w:=5) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (5^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  exact one _

private theorem good_61 {b : ℕ} (_hb : 0≤b) : Good b 61 := by
  change Good b (61^1)
  apply checkNode prime_61 (Or.inl rfl)
  change Factors (Good b) (2^1*31)
  refine factor (P:=Good b) (e:=1) (w:=31) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (31^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_31 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_31 (by omega)
  exact one _

private theorem good_67 {b : ℕ} (hb : 3≤b) : Good b 67 := by
  change Good b (67^1)
  apply checkNode prime_67 (Or.inl rfl)
  change Factors (Good b) (2^2*17)
  refine factor (P:=Good b) (e:=2) (w:=17) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (17^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  exact one _

private theorem good_71 {b : ℕ} (hb : 3≤b) : Good b 71 := by
  change Good b (71^1)
  apply checkNode prime_71 (Or.inl rfl)
  change Factors (Good b) (2^3*9)
  refine factor (P:=Good b) (e:=3) (w:=9) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  exact one _

private theorem good_73 {b : ℕ} (_hb : 0≤b) : Good b 73 := by
  change Good b (73^1)
  apply checkNode prime_73 (Or.inl rfl)
  change Factors (Good b) (2^1*37)
  refine factor (P:=Good b) (e:=1) (w:=37) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (37^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_37 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_37 (by omega)
  exact one _

private theorem good_79 {b : ℕ} (_hb : 0≤b) : Good b 79 := by
  change Good b (79^1)
  apply checkNode prime_79 (Or.inl rfl)
  change Factors (Good b) (2^4*5)
  refine factor (P:=Good b) (e:=4) (w:=5) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  exact one _

private theorem good_81 {b : ℕ} (hb : 3≤b) : Good b 81 := by
  change Good b (3^4)
  apply checkNode prime_3 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*41)
  refine factor (P:=Good b) (e:=1) (w:=41) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (41^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_41 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_41 (by omega)
  exact one _

private theorem good_83 {b : ℕ} (_hb : 0≤b) : Good b 83 := by
  change Good b (83^1)
  apply checkNode prime_83 (Or.inl rfl)
  change Factors (Good b) (2^2*21)
  refine factor (P:=Good b) (e:=2) (w:=21) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*7)
  refine factor (P:=Good b) (e:=1) (w:=7) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (7^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  exact one _

private theorem good_89 {b : ℕ} (hb : 3≤b) : Good b 89 := by
  change Good b (89^1)
  apply checkNode prime_89 (Or.inl rfl)
  change Factors (Good b) (2^1*45)
  refine factor (P:=Good b) (e:=1) (w:=45) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*5)
  refine factor (P:=Good b) (e:=2) (w:=5) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (5^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  exact one _

private theorem good_97 {b : ℕ} (hb : 7≤b) : Good b 97 := by
  change Good b (97^1)
  apply checkNode prime_97 (Or.inl rfl)
  change Factors (Good b) (2^1*49)
  refine factor (P:=Good b) (e:=1) (w:=49) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_49 (by omega)
  exact one _

private theorem good_101 {b : ℕ} (hb : 3≤b) : Good b 101 := by
  change Good b (101^1)
  apply checkNode prime_101 (Or.inl rfl)
  change Factors (Good b) (2^1*51)
  refine factor (P:=Good b) (e:=1) (w:=51) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*17)
  refine factor (P:=Good b) (e:=1) (w:=17) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (17^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  exact one _

private theorem good_103 {b : ℕ} (_hb : 0≤b) : Good b 103 := by
  change Good b (103^1)
  apply checkNode prime_103 (Or.inl rfl)
  change Factors (Good b) (2^3*13)
  refine factor (P:=Good b) (e:=3) (w:=13) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (13^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  exact one _

private theorem good_107 {b : ℕ} (hb : 3≤b) : Good b 107 := by
  change Good b (107^1)
  apply checkNode prime_107 (Or.inl rfl)
  change Factors (Good b) (2^2*27)
  refine factor (P:=Good b) (e:=2) (w:=27) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^3*1)
  refine factor (P:=Good b) (e:=3) (w:=1) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_27 (by omega)
  exact one _

private theorem good_109 {b : ℕ} (_hb : 0≤b) : Good b 109 := by
  change Good b (109^1)
  apply checkNode prime_109 (Or.inl rfl)
  change Factors (Good b) (2^1*55)
  refine factor (P:=Good b) (e:=1) (w:=55) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*11)
  refine factor (P:=Good b) (e:=1) (w:=11) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (11^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  exact one _

private theorem good_113 {b : ℕ} (_hb : 0≤b) : Good b 113 := by
  change Good b (113^1)
  apply checkNode prime_113 (Or.inl rfl)
  change Factors (Good b) (2^1*57)
  refine factor (P:=Good b) (e:=1) (w:=57) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*19)
  refine factor (P:=Good b) (e:=1) (w:=19) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (19^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  exact one _

private theorem good_121 {b : ℕ} (hb : 11≤b) : Good b 121 := by
  change Good b (11^2)
  apply checkNode prime_11 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*61)
  refine factor (P:=Good b) (e:=1) (w:=61) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (61^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_61 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_61 (by omega)
  exact one _

private theorem good_125 {b : ℕ} (hb : 5≤b) : Good b 125 := by
  change Good b (5^3)
  apply checkNode prime_5 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*63)
  refine factor (P:=Good b) (e:=1) (w:=63) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*7)
  refine factor (P:=Good b) (e:=2) (w:=7) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (7^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  exact one _

private theorem good_127 {b : ℕ} (_hb : 0≤b) : Good b 127 := by
  change Good b (127^1)
  apply checkNode prime_127 (Or.inl rfl)
  change Factors (Good b) (2^7*1)
  refine factor (P:=Good b) (e:=7) (w:=1) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  exact one _

private theorem good_131 {b : ℕ} (_hb : 0≤b) : Good b 131 := by
  change Good b (131^1)
  apply checkNode prime_131 (Or.inl rfl)
  change Factors (Good b) (2^2*33)
  refine factor (P:=Good b) (e:=2) (w:=33) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*11)
  refine factor (P:=Good b) (e:=1) (w:=11) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (11^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  exact one _

private theorem good_137 {b : ℕ} (_hb : 0≤b) : Good b 137 := by
  change Good b (137^1)
  apply checkNode prime_137 (Or.inl rfl)
  change Factors (Good b) (2^1*69)
  refine factor (P:=Good b) (e:=1) (w:=69) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*23)
  refine factor (P:=Good b) (e:=1) (w:=23) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (23^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_23 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_23 (by omega)
  exact one _

private theorem good_139 {b : ℕ} (_hb : 0≤b) : Good b 139 := by
  change Good b (139^1)
  apply checkNode prime_139 (Or.inl rfl)
  change Factors (Good b) (2^2*35)
  refine factor (P:=Good b) (e:=2) (w:=35) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*7)
  refine factor (P:=Good b) (e:=1) (w:=7) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (7^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  exact one _

private theorem good_149 {b : ℕ} (hb : 5≤b) : Good b 149 := by
  change Good b (149^1)
  apply checkNode prime_149 (Or.inl rfl)
  change Factors (Good b) (2^1*75)
  refine factor (P:=Good b) (e:=1) (w:=75) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*25)
  refine factor (P:=Good b) (e:=1) (w:=25) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (5^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_25 (by omega)
  exact one _

private theorem good_151 {b : ℕ} (_hb : 0≤b) : Good b 151 := by
  change Good b (151^1)
  apply checkNode prime_151 (Or.inl rfl)
  change Factors (Good b) (2^3*19)
  refine factor (P:=Good b) (e:=3) (w:=19) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (19^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  exact one _

private theorem good_157 {b : ℕ} (_hb : 0≤b) : Good b 157 := by
  change Good b (157^1)
  apply checkNode prime_157 (Or.inl rfl)
  change Factors (Good b) (2^1*79)
  refine factor (P:=Good b) (e:=1) (w:=79) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (79^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_79 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_79 (by omega)
  exact one _

private theorem good_167 {b : ℕ} (_hb : 0≤b) : Good b 167 := by
  change Good b (167^1)
  apply checkNode prime_167 (Or.inl rfl)
  change Factors (Good b) (2^3*21)
  refine factor (P:=Good b) (e:=3) (w:=21) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*7)
  refine factor (P:=Good b) (e:=1) (w:=7) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (7^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  exact one _

private theorem good_169 {b : ℕ} (hb : 13≤b) : Good b 169 := by
  change Good b (13^2)
  apply checkNode prime_13 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*85)
  refine factor (P:=Good b) (e:=1) (w:=85) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*17)
  refine factor (P:=Good b) (e:=1) (w:=17) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (17^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  exact one _

private theorem good_173 {b : ℕ} (_hb : 0≤b) : Good b 173 := by
  change Good b (173^1)
  apply checkNode prime_173 (Or.inl rfl)
  change Factors (Good b) (2^1*87)
  refine factor (P:=Good b) (e:=1) (w:=87) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*29)
  refine factor (P:=Good b) (e:=1) (w:=29) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (29^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_29 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_29 (by omega)
  exact one _

private theorem good_181 {b : ℕ} (_hb : 0≤b) : Good b 181 := by
  change Good b (181^1)
  apply checkNode prime_181 (Or.inl rfl)
  change Factors (Good b) (2^1*91)
  refine factor (P:=Good b) (e:=1) (w:=91) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*13)
  refine factor (P:=Good b) (e:=1) (w:=13) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (13^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  exact one _

private theorem good_191 {b : ℕ} (_hb : 0≤b) : Good b 191 := by
  change Good b (191^1)
  apply checkNode prime_191 (Or.inl rfl)
  change Factors (Good b) (2^6*3)
  refine factor (P:=Good b) (e:=6) (w:=3) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  exact one _

private theorem good_193 {b : ℕ} (hb : 7≤b) : Good b 193 := by
  change Good b (193^1)
  apply checkNode prime_193 (Or.inl rfl)
  change Factors (Good b) (2^1*97)
  refine factor (P:=Good b) (e:=1) (w:=97) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (97^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_97 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_97 (by omega)
  exact one _

private theorem good_197 {b : ℕ} (hb : 3≤b) : Good b 197 := by
  change Good b (197^1)
  apply checkNode prime_197 (Or.inl rfl)
  change Factors (Good b) (2^1*99)
  refine factor (P:=Good b) (e:=1) (w:=99) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*11)
  refine factor (P:=Good b) (e:=2) (w:=11) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (11^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  exact one _

private theorem good_199 {b : ℕ} (hb : 5≤b) : Good b 199 := by
  change Good b (199^1)
  apply checkNode prime_199 (Or.inl rfl)
  change Factors (Good b) (2^3*25)
  refine factor (P:=Good b) (e:=3) (w:=25) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_25 (by omega)
  exact one _

private theorem good_211 {b : ℕ} (hb : 3≤b) : Good b 211 := by
  change Good b (211^1)
  apply checkNode prime_211 (Or.inl rfl)
  change Factors (Good b) (2^2*53)
  refine factor (P:=Good b) (e:=2) (w:=53) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (53^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_53 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_53 (by omega)
  exact one _

private theorem good_227 {b : ℕ} (_hb : 0≤b) : Good b 227 := by
  change Good b (227^1)
  apply checkNode prime_227 (Or.inl rfl)
  change Factors (Good b) (2^2*57)
  refine factor (P:=Good b) (e:=2) (w:=57) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*19)
  refine factor (P:=Good b) (e:=1) (w:=19) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (19^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  exact one _

private theorem good_229 {b : ℕ} (_hb : 0≤b) : Good b 229 := by
  change Good b (229^1)
  apply checkNode prime_229 (Or.inl rfl)
  change Factors (Good b) (2^1*115)
  refine factor (P:=Good b) (e:=1) (w:=115) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*23)
  refine factor (P:=Good b) (e:=1) (w:=23) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (23^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_23 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_23 (by omega)
  exact one _

private theorem good_233 {b : ℕ} (hb : 3≤b) : Good b 233 := by
  change Good b (233^1)
  apply checkNode prime_233 (Or.inl rfl)
  change Factors (Good b) (2^1*117)
  refine factor (P:=Good b) (e:=1) (w:=117) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*13)
  refine factor (P:=Good b) (e:=2) (w:=13) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (13^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  exact one _

private theorem good_241 {b : ℕ} (hb : 11≤b) : Good b 241 := by
  change Good b (241^1)
  apply checkNode prime_241 (Or.inl rfl)
  change Factors (Good b) (2^1*121)
  refine factor (P:=Good b) (e:=1) (w:=121) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (11^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_121 (by omega)
  exact one _

private theorem good_243 {b : ℕ} (hb : 3≤b) : Good b 243 := by
  change Good b (3^5)
  apply checkNode prime_3 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^2*61)
  refine factor (P:=Good b) (e:=2) (w:=61) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (61^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_61 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_61 (by omega)
  exact one _

private theorem good_251 {b : ℕ} (hb : 3≤b) : Good b 251 := by
  change Good b (251^1)
  apply checkNode prime_251 (Or.inl rfl)
  change Factors (Good b) (2^2*63)
  refine factor (P:=Good b) (e:=2) (w:=63) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*7)
  refine factor (P:=Good b) (e:=2) (w:=7) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (7^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  exact one _

private theorem good_257 {b : ℕ} (_hb : 0≤b) : Good b 257 := by
  change Good b (257^1)
  apply checkNode prime_257 (Or.inl rfl)
  change Factors (Good b) (2^1*129)
  refine factor (P:=Good b) (e:=1) (w:=129) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*43)
  refine factor (P:=Good b) (e:=1) (w:=43) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (43^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_43 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43 (by omega)
  exact one _

private theorem good_269 {b : ℕ} (hb : 3≤b) : Good b 269 := by
  change Good b (269^1)
  apply checkNode prime_269 (Or.inl rfl)
  change Factors (Good b) (2^1*135)
  refine factor (P:=Good b) (e:=1) (w:=135) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^3*5)
  refine factor (P:=Good b) (e:=3) (w:=5) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_27 (by omega)
  change Factors (Good b) (5^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  exact one _

private theorem good_271 {b : ℕ} (hb : 3≤b) : Good b 271 := by
  change Good b (271^1)
  apply checkNode prime_271 (Or.inl rfl)
  change Factors (Good b) (2^4*17)
  refine factor (P:=Good b) (e:=4) (w:=17) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (17^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  exact one _

private theorem good_277 {b : ℕ} (_hb : 0≤b) : Good b 277 := by
  change Good b (277^1)
  apply checkNode prime_277 (Or.inl rfl)
  change Factors (Good b) (2^1*139)
  refine factor (P:=Good b) (e:=1) (w:=139) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (139^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_139 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_139 (by omega)
  exact one _

private theorem good_281 {b : ℕ} (_hb : 0≤b) : Good b 281 := by
  change Good b (281^1)
  apply checkNode prime_281 (Or.inl rfl)
  change Factors (Good b) (2^1*141)
  refine factor (P:=Good b) (e:=1) (w:=141) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*47)
  refine factor (P:=Good b) (e:=1) (w:=47) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (47^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_47 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_47 (by omega)
  exact one _

private theorem good_283 {b : ℕ} (hb : 3≤b) : Good b 283 := by
  change Good b (283^1)
  apply checkNode prime_283 (Or.inl rfl)
  change Factors (Good b) (2^2*71)
  refine factor (P:=Good b) (e:=2) (w:=71) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (71^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_71 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_71 (by omega)
  exact one _

private theorem good_289 {b : ℕ} (hb : 17≤b) : Good b 289 := by
  change Good b (17^2)
  apply checkNode prime_17 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*145)
  refine factor (P:=Good b) (e:=1) (w:=145) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*29)
  refine factor (P:=Good b) (e:=1) (w:=29) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (29^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_29 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_29 (by omega)
  exact one _

private theorem good_293 {b : ℕ} (hb : 7≤b) : Good b 293 := by
  change Good b (293^1)
  apply checkNode prime_293 (Or.inl rfl)
  change Factors (Good b) (2^1*147)
  refine factor (P:=Good b) (e:=1) (w:=147) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*49)
  refine factor (P:=Good b) (e:=1) (w:=49) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (7^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_49 (by omega)
  exact one _

private theorem good_307 {b : ℕ} (_hb : 0≤b) : Good b 307 := by
  change Good b (307^1)
  apply checkNode prime_307 (Or.inl rfl)
  change Factors (Good b) (2^2*77)
  refine factor (P:=Good b) (e:=2) (w:=77) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*11)
  refine factor (P:=Good b) (e:=1) (w:=11) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (11^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  exact one _

private theorem good_311 {b : ℕ} (_hb : 0≤b) : Good b 311 := by
  change Good b (311^1)
  apply checkNode prime_311 (Or.inl rfl)
  change Factors (Good b) (2^3*39)
  refine factor (P:=Good b) (e:=3) (w:=39) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*13)
  refine factor (P:=Good b) (e:=1) (w:=13) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (13^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  exact one _

private theorem good_313 {b : ℕ} (_hb : 0≤b) : Good b 313 := by
  change Good b (313^1)
  apply checkNode prime_313 (Or.inl rfl)
  change Factors (Good b) (2^1*157)
  refine factor (P:=Good b) (e:=1) (w:=157) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (157^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_157 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_157 (by omega)
  exact one _

private theorem good_331 {b : ℕ} (_hb : 0≤b) : Good b 331 := by
  change Good b (331^1)
  apply checkNode prime_331 (Or.inl rfl)
  change Factors (Good b) (2^2*83)
  refine factor (P:=Good b) (e:=2) (w:=83) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (83^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_83 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_83 (by omega)
  exact one _

private theorem good_337 {b : ℕ} (hb : 13≤b) : Good b 337 := by
  change Good b (337^1)
  apply checkNode prime_337 (Or.inl rfl)
  change Factors (Good b) (2^1*169)
  refine factor (P:=Good b) (e:=1) (w:=169) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (13^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_169 (by omega)
  exact one _

private theorem good_343 {b : ℕ} (hb : 7≤b) : Good b 343 := by
  change Good b (7^3)
  apply checkNode prime_7 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^3*43)
  refine factor (P:=Good b) (e:=3) (w:=43) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (43^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_43 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43 (by omega)
  exact one _

private theorem good_347 {b : ℕ} (_hb : 0≤b) : Good b 347 := by
  change Good b (347^1)
  apply checkNode prime_347 (Or.inl rfl)
  change Factors (Good b) (2^2*87)
  refine factor (P:=Good b) (e:=2) (w:=87) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*29)
  refine factor (P:=Good b) (e:=1) (w:=29) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (29^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_29 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_29 (by omega)
  exact one _

private theorem good_349 {b : ℕ} (hb : 5≤b) : Good b 349 := by
  change Good b (349^1)
  apply checkNode prime_349 (Or.inl rfl)
  change Factors (Good b) (2^1*175)
  refine factor (P:=Good b) (e:=1) (w:=175) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^2*7)
  refine factor (P:=Good b) (e:=2) (w:=7) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_25 (by omega)
  change Factors (Good b) (7^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  exact one _

private theorem good_353 {b : ℕ} (_hb : 0≤b) : Good b 353 := by
  change Good b (353^1)
  apply checkNode prime_353 (Or.inl rfl)
  change Factors (Good b) (2^1*177)
  refine factor (P:=Good b) (e:=1) (w:=177) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*59)
  refine factor (P:=Good b) (e:=1) (w:=59) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (59^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_59 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_59 (by omega)
  exact one _

private theorem good_361 {b : ℕ} (hb : 19≤b) : Good b 361 := by
  change Good b (19^2)
  apply checkNode prime_19 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*181)
  refine factor (P:=Good b) (e:=1) (w:=181) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (181^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_181 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_181 (by omega)
  exact one _

private theorem good_367 {b : ℕ} (_hb : 0≤b) : Good b 367 := by
  change Good b (367^1)
  apply checkNode prime_367 (Or.inl rfl)
  change Factors (Good b) (2^4*23)
  refine factor (P:=Good b) (e:=4) (w:=23) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (23^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_23 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_23 (by omega)
  exact one _

private theorem good_373 {b : ℕ} (hb : 3≤b) : Good b 373 := by
  change Good b (373^1)
  apply checkNode prime_373 (Or.inl rfl)
  change Factors (Good b) (2^1*187)
  refine factor (P:=Good b) (e:=1) (w:=187) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (11^1*17)
  refine factor (P:=Good b) (e:=1) (w:=17) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (17^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  exact one _

private theorem good_383 {b : ℕ} (_hb : 0≤b) : Good b 383 := by
  change Good b (383^1)
  apply checkNode prime_383 (Or.inl rfl)
  change Factors (Good b) (2^7*3)
  refine factor (P:=Good b) (e:=7) (w:=3) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  exact one _

private theorem good_397 {b : ℕ} (hb : 5≤b) : Good b 397 := by
  change Good b (397^1)
  apply checkNode prime_397 (Or.inl rfl)
  change Factors (Good b) (2^1*199)
  refine factor (P:=Good b) (e:=1) (w:=199) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (199^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_199 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_199 (by omega)
  exact one _

private theorem good_401 {b : ℕ} (hb : 3≤b) : Good b 401 := by
  change Good b (401^1)
  apply checkNode prime_401 (Or.inl rfl)
  change Factors (Good b) (2^1*201)
  refine factor (P:=Good b) (e:=1) (w:=201) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*67)
  refine factor (P:=Good b) (e:=1) (w:=67) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (67^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_67 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_67 (by omega)
  exact one _

private theorem good_409 {b : ℕ} (_hb : 0≤b) : Good b 409 := by
  change Good b (409^1)
  apply checkNode prime_409 (Or.inl rfl)
  change Factors (Good b) (2^1*205)
  refine factor (P:=Good b) (e:=1) (w:=205) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*41)
  refine factor (P:=Good b) (e:=1) (w:=41) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (41^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_41 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_41 (by omega)
  exact one _

private theorem good_421 {b : ℕ} (hb : 3≤b) : Good b 421 := by
  change Good b (421^1)
  apply checkNode prime_421 (Or.inl rfl)
  change Factors (Good b) (2^1*211)
  refine factor (P:=Good b) (e:=1) (w:=211) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (211^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_211 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_211 (by omega)
  exact one _

private theorem good_433 {b : ℕ} (_hb : 0≤b) : Good b 433 := by
  change Good b (433^1)
  apply checkNode prime_433 (Or.inl rfl)
  change Factors (Good b) (2^1*217)
  refine factor (P:=Good b) (e:=1) (w:=217) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*31)
  refine factor (P:=Good b) (e:=1) (w:=31) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (31^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_31 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_31 (by omega)
  exact one _

private theorem good_449 {b : ℕ} (hb : 5≤b) : Good b 449 := by
  change Good b (449^1)
  apply checkNode prime_449 (Or.inl rfl)
  change Factors (Good b) (2^1*225)
  refine factor (P:=Good b) (e:=1) (w:=225) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*25)
  refine factor (P:=Good b) (e:=2) (w:=25) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (5^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_25 (by omega)
  exact one _

private theorem good_457 {b : ℕ} (_hb : 0≤b) : Good b 457 := by
  change Good b (457^1)
  apply checkNode prime_457 (Or.inl rfl)
  change Factors (Good b) (2^1*229)
  refine factor (P:=Good b) (e:=1) (w:=229) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (229^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_229 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_229 (by omega)
  exact one _

private theorem good_499 {b : ℕ} (hb : 5≤b) : Good b 499 := by
  change Good b (499^1)
  apply checkNode prime_499 (Or.inl rfl)
  change Factors (Good b) (2^2*125)
  refine factor (P:=Good b) (e:=2) (w:=125) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^3*1)
  refine factor (P:=Good b) (e:=3) (w:=1) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_125 (by omega)
  exact one _

private theorem good_509 {b : ℕ} (hb : 3≤b) : Good b 509 := by
  change Good b (509^1)
  apply checkNode prime_509 (Or.inl rfl)
  change Factors (Good b) (2^1*255)
  refine factor (P:=Good b) (e:=1) (w:=255) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*85)
  refine factor (P:=Good b) (e:=1) (w:=85) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (5^1*17)
  refine factor (P:=Good b) (e:=1) (w:=17) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (17^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  exact one _

private theorem good_521 {b : ℕ} (hb : 3≤b) : Good b 521 := by
  change Good b (521^1)
  apply checkNode prime_521 (Or.inl rfl)
  change Factors (Good b) (2^1*261)
  refine factor (P:=Good b) (e:=1) (w:=261) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*29)
  refine factor (P:=Good b) (e:=2) (w:=29) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (29^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_29 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_29 (by omega)
  exact one _

private theorem good_523 {b : ℕ} (_hb : 0≤b) : Good b 523 := by
  change Good b (523^1)
  apply checkNode prime_523 (Or.inl rfl)
  change Factors (Good b) (2^2*131)
  refine factor (P:=Good b) (e:=2) (w:=131) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (131^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_131 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_131 (by omega)
  exact one _

private theorem good_529 {b : ℕ} (hb : 23≤b) : Good b 529 := by
  change Good b (23^2)
  apply checkNode prime_23 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*265)
  refine factor (P:=Good b) (e:=1) (w:=265) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*53)
  refine factor (P:=Good b) (e:=1) (w:=53) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (53^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_53 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_53 (by omega)
  exact one _

private theorem good_547 {b : ℕ} (_hb : 0≤b) : Good b 547 := by
  change Good b (547^1)
  apply checkNode prime_547 (Or.inl rfl)
  change Factors (Good b) (2^2*137)
  refine factor (P:=Good b) (e:=2) (w:=137) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (137^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_137 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_137 (by omega)
  exact one _

private theorem good_557 {b : ℕ} (hb : 3≤b) : Good b 557 := by
  change Good b (557^1)
  apply checkNode prime_557 (Or.inl rfl)
  change Factors (Good b) (2^1*279)
  refine factor (P:=Good b) (e:=1) (w:=279) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*31)
  refine factor (P:=Good b) (e:=2) (w:=31) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (31^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_31 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_31 (by omega)
  exact one _

private theorem good_563 {b : ℕ} (_hb : 0≤b) : Good b 563 := by
  change Good b (563^1)
  apply checkNode prime_563 (Or.inl rfl)
  change Factors (Good b) (2^2*141)
  refine factor (P:=Good b) (e:=2) (w:=141) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*47)
  refine factor (P:=Good b) (e:=1) (w:=47) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (47^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_47 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_47 (by omega)
  exact one _

private theorem good_571 {b : ℕ} (_hb : 0≤b) : Good b 571 := by
  change Good b (571^1)
  apply checkNode prime_571 (Or.inl rfl)
  change Factors (Good b) (2^2*143)
  refine factor (P:=Good b) (e:=2) (w:=143) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (11^1*13)
  refine factor (P:=Good b) (e:=1) (w:=13) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (13^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  exact one _

private theorem good_601 {b : ℕ} (_hb : 0≤b) : Good b 601 := by
  change Good b (601^1)
  apply checkNode prime_601 (Or.inl rfl)
  change Factors (Good b) (2^1*301)
  refine factor (P:=Good b) (e:=1) (w:=301) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*43)
  refine factor (P:=Good b) (e:=1) (w:=43) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (43^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_43 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43 (by omega)
  exact one _

private theorem good_617 {b : ℕ} (_hb : 0≤b) : Good b 617 := by
  change Good b (617^1)
  apply checkNode prime_617 (Or.inl rfl)
  change Factors (Good b) (2^1*309)
  refine factor (P:=Good b) (e:=1) (w:=309) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*103)
  refine factor (P:=Good b) (e:=1) (w:=103) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (103^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_103 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_103 (by omega)
  exact one _

private theorem good_625 {b : ℕ} (hb : 5≤b) : Good b 625 := by
  change Good b (5^4)
  apply checkNode prime_5 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*313)
  refine factor (P:=Good b) (e:=1) (w:=313) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (313^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_313 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_313 (by omega)
  exact one _

private theorem good_641 {b : ℕ} (hb : 3≤b) : Good b 641 := by
  change Good b (641^1)
  apply checkNode prime_641 (Or.inl rfl)
  change Factors (Good b) (2^1*321)
  refine factor (P:=Good b) (e:=1) (w:=321) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*107)
  refine factor (P:=Good b) (e:=1) (w:=107) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (107^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_107 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_107 (by omega)
  exact one _

private theorem good_653 {b : ℕ} (_hb : 0≤b) : Good b 653 := by
  change Good b (653^1)
  apply checkNode prime_653 (Or.inl rfl)
  change Factors (Good b) (2^1*327)
  refine factor (P:=Good b) (e:=1) (w:=327) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*109)
  refine factor (P:=Good b) (e:=1) (w:=109) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (109^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_109 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_109 (by omega)
  exact one _

private theorem good_661 {b : ℕ} (_hb : 0≤b) : Good b 661 := by
  change Good b (661^1)
  apply checkNode prime_661 (Or.inl rfl)
  change Factors (Good b) (2^1*331)
  refine factor (P:=Good b) (e:=1) (w:=331) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (331^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_331 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_331 (by omega)
  exact one _

private theorem good_673 {b : ℕ} (hb : 13≤b) : Good b 673 := by
  change Good b (673^1)
  apply checkNode prime_673 (Or.inl rfl)
  change Factors (Good b) (2^1*337)
  refine factor (P:=Good b) (e:=1) (w:=337) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (337^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_337 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_337 (by omega)
  exact one _

private theorem good_683 {b : ℕ} (hb : 3≤b) : Good b 683 := by
  change Good b (683^1)
  apply checkNode prime_683 (Or.inl rfl)
  change Factors (Good b) (2^2*171)
  refine factor (P:=Good b) (e:=2) (w:=171) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*19)
  refine factor (P:=Good b) (e:=2) (w:=19) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (19^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  exact one _

private theorem good_709 {b : ℕ} (hb : 3≤b) : Good b 709 := by
  change Good b (709^1)
  apply checkNode prime_709 (Or.inl rfl)
  change Factors (Good b) (2^1*355)
  refine factor (P:=Good b) (e:=1) (w:=355) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*71)
  refine factor (P:=Good b) (e:=1) (w:=71) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (71^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_71 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_71 (by omega)
  exact one _

private theorem good_729 {b : ℕ} (hb : 3≤b) : Good b 729 := by
  change Good b (3^6)
  apply checkNode prime_3 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*365)
  refine factor (P:=Good b) (e:=1) (w:=365) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*73)
  refine factor (P:=Good b) (e:=1) (w:=73) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (73^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_73 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_73 (by omega)
  exact one _

private theorem good_743 {b : ℕ} (_hb : 0≤b) : Good b 743 := by
  change Good b (743^1)
  apply checkNode prime_743 (Or.inl rfl)
  change Factors (Good b) (2^3*93)
  refine factor (P:=Good b) (e:=3) (w:=93) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*31)
  refine factor (P:=Good b) (e:=1) (w:=31) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (31^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_31 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_31 (by omega)
  exact one _

private theorem good_761 {b : ℕ} (_hb : 0≤b) : Good b 761 := by
  change Good b (761^1)
  apply checkNode prime_761 (Or.inl rfl)
  change Factors (Good b) (2^1*381)
  refine factor (P:=Good b) (e:=1) (w:=381) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*127)
  refine factor (P:=Good b) (e:=1) (w:=127) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (127^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_127 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_127 (by omega)
  exact one _

private theorem good_769 {b : ℕ} (_hb : 0≤b) : Good b 769 := by
  change Good b (769^1)
  apply checkNode prime_769 (Or.inl rfl)
  change Factors (Good b) (2^1*385)
  refine factor (P:=Good b) (e:=1) (w:=385) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*77)
  refine factor (P:=Good b) (e:=1) (w:=77) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (7^1*11)
  refine factor (P:=Good b) (e:=1) (w:=11) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (11^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  exact one _

private theorem good_827 {b : ℕ} (hb : 3≤b) : Good b 827 := by
  change Good b (827^1)
  apply checkNode prime_827 (Or.inl rfl)
  change Factors (Good b) (2^2*207)
  refine factor (P:=Good b) (e:=2) (w:=207) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*23)
  refine factor (P:=Good b) (e:=2) (w:=23) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (23^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_23 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_23 (by omega)
  exact one _

private theorem good_829 {b : ℕ} (_hb : 0≤b) : Good b 829 := by
  change Good b (829^1)
  apply checkNode prime_829 (Or.inl rfl)
  change Factors (Good b) (2^1*415)
  refine factor (P:=Good b) (e:=1) (w:=415) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*83)
  refine factor (P:=Good b) (e:=1) (w:=83) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (83^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_83 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_83 (by omega)
  exact one _

private theorem good_841 {b : ℕ} (hb : 29≤b) : Good b 841 := by
  change Good b (29^2)
  apply checkNode prime_29 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*421)
  refine factor (P:=Good b) (e:=1) (w:=421) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (421^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_421 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_421 (by omega)
  exact one _

private theorem good_859 {b : ℕ} (_hb : 0≤b) : Good b 859 := by
  change Good b (859^1)
  apply checkNode prime_859 (Or.inl rfl)
  change Factors (Good b) (2^2*215)
  refine factor (P:=Good b) (e:=2) (w:=215) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*43)
  refine factor (P:=Good b) (e:=1) (w:=43) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (43^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_43 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43 (by omega)
  exact one _

private theorem good_911 {b : ℕ} (_hb : 0≤b) : Good b 911 := by
  change Good b (911^1)
  apply checkNode prime_911 (Or.inl rfl)
  change Factors (Good b) (2^4*57)
  refine factor (P:=Good b) (e:=4) (w:=57) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*19)
  refine factor (P:=Good b) (e:=1) (w:=19) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (19^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  exact one _

private theorem good_953 {b : ℕ} (hb : 3≤b) : Good b 953 := by
  change Good b (953^1)
  apply checkNode prime_953 (Or.inl rfl)
  change Factors (Good b) (2^1*477)
  refine factor (P:=Good b) (e:=1) (w:=477) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*53)
  refine factor (P:=Good b) (e:=2) (w:=53) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (53^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_53 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_53 (by omega)
  exact one _

private theorem good_961 {b : ℕ} (hb : 31≤b) : Good b 961 := by
  change Good b (31^2)
  apply checkNode prime_31 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*481)
  refine factor (P:=Good b) (e:=1) (w:=481) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (13^1*37)
  refine factor (P:=Good b) (e:=1) (w:=37) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (37^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_37 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_37 (by omega)
  exact one _

private theorem good_967 {b : ℕ} (hb : 11≤b) : Good b 967 := by
  change Good b (967^1)
  apply checkNode prime_967 (Or.inl rfl)
  change Factors (Good b) (2^3*121)
  refine factor (P:=Good b) (e:=3) (w:=121) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (11^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_121 (by omega)
  exact one _

private theorem good_971 {b : ℕ} (hb : 3≤b) : Good b 971 := by
  change Good b (971^1)
  apply checkNode prime_971 (Or.inl rfl)
  change Factors (Good b) (2^2*243)
  refine factor (P:=Good b) (e:=2) (w:=243) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^5*1)
  refine factor (P:=Good b) (e:=5) (w:=1) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_243 (by omega)
  exact one _

private theorem good_1009 {b : ℕ} (hb : 3≤b) : Good b 1009 := by
  change Good b (1009^1)
  apply checkNode prime_1009 (Or.inl rfl)
  change Factors (Good b) (2^1*505)
  refine factor (P:=Good b) (e:=1) (w:=505) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*101)
  refine factor (P:=Good b) (e:=1) (w:=101) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (101^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_101 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_101 (by omega)
  exact one _

private theorem good_1013 {b : ℕ} (hb : 13≤b) : Good b 1013 := by
  change Good b (1013^1)
  apply checkNode prime_1013 (Or.inl rfl)
  change Factors (Good b) (2^1*507)
  refine factor (P:=Good b) (e:=1) (w:=507) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*169)
  refine factor (P:=Good b) (e:=1) (w:=169) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (13^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_169 (by omega)
  exact one _

private theorem good_1069 {b : ℕ} (hb : 3≤b) : Good b 1069 := by
  change Good b (1069^1)
  apply checkNode prime_1069 (Or.inl rfl)
  change Factors (Good b) (2^1*535)
  refine factor (P:=Good b) (e:=1) (w:=535) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*107)
  refine factor (P:=Good b) (e:=1) (w:=107) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (107^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_107 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_107 (by omega)
  exact one _

private theorem good_1117 {b : ℕ} (_hb : 0≤b) : Good b 1117 := by
  change Good b (1117^1)
  apply checkNode prime_1117 (Or.inl rfl)
  change Factors (Good b) (2^1*559)
  refine factor (P:=Good b) (e:=1) (w:=559) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (13^1*43)
  refine factor (P:=Good b) (e:=1) (w:=43) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (43^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_43 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43 (by omega)
  exact one _

private theorem good_1129 {b : ℕ} (_hb : 0≤b) : Good b 1129 := by
  change Good b (1129^1)
  apply checkNode prime_1129 (Or.inl rfl)
  change Factors (Good b) (2^1*565)
  refine factor (P:=Good b) (e:=1) (w:=565) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*113)
  refine factor (P:=Good b) (e:=1) (w:=113) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (113^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_113 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_113 (by omega)
  exact one _

private theorem good_1171 {b : ℕ} (hb : 7≤b) : Good b 1171 := by
  change Good b (1171^1)
  apply checkNode prime_1171 (Or.inl rfl)
  change Factors (Good b) (2^2*293)
  refine factor (P:=Good b) (e:=2) (w:=293) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (293^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_293 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_293 (by omega)
  exact one _

private theorem good_1201 {b : ℕ} (_hb : 0≤b) : Good b 1201 := by
  change Good b (1201^1)
  apply checkNode prime_1201 (Or.inl rfl)
  change Factors (Good b) (2^1*601)
  refine factor (P:=Good b) (e:=1) (w:=601) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (601^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_601 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_601 (by omega)
  exact one _

private theorem good_1321 {b : ℕ} (_hb : 0≤b) : Good b 1321 := by
  change Good b (1321^1)
  apply checkNode prime_1321 (Or.inl rfl)
  change Factors (Good b) (2^1*661)
  refine factor (P:=Good b) (e:=1) (w:=661) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (661^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_661 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_661 (by omega)
  exact one _

private theorem good_1331 {b : ℕ} (hb : 11≤b) : Good b 1331 := by
  change Good b (11^3)
  apply checkNode prime_11 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^2*333)
  refine factor (P:=Good b) (e:=2) (w:=333) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*37)
  refine factor (P:=Good b) (e:=2) (w:=37) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (37^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_37 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_37 (by omega)
  exact one _

private theorem good_1361 {b : ℕ} (_hb : 0≤b) : Good b 1361 := by
  change Good b (1361^1)
  apply checkNode prime_1361 (Or.inl rfl)
  change Factors (Good b) (2^1*681)
  refine factor (P:=Good b) (e:=1) (w:=681) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*227)
  refine factor (P:=Good b) (e:=1) (w:=227) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (227^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_227 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_227 (by omega)
  exact one _

private theorem good_1429 {b : ℕ} (_hb : 0≤b) : Good b 1429 := by
  change Good b (1429^1)
  apply checkNode prime_1429 (Or.inl rfl)
  change Factors (Good b) (2^1*715)
  refine factor (P:=Good b) (e:=1) (w:=715) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*143)
  refine factor (P:=Good b) (e:=1) (w:=143) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (11^1*13)
  refine factor (P:=Good b) (e:=1) (w:=13) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (13^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  exact one _

private theorem good_1447 {b : ℕ} (_hb : 0≤b) : Good b 1447 := by
  change Good b (1447^1)
  apply checkNode prime_1447 (Or.inl rfl)
  change Factors (Good b) (2^3*181)
  refine factor (P:=Good b) (e:=3) (w:=181) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (181^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_181 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_181 (by omega)
  exact one _

private theorem good_1549 {b : ℕ} (hb : 5≤b) : Good b 1549 := by
  change Good b (1549^1)
  apply checkNode prime_1549 (Or.inl rfl)
  change Factors (Good b) (2^1*775)
  refine factor (P:=Good b) (e:=1) (w:=775) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^2*31)
  refine factor (P:=Good b) (e:=2) (w:=31) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_25 (by omega)
  change Factors (Good b) (31^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_31 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_31 (by omega)
  exact one _

private theorem good_1613 {b : ℕ} (hb : 3≤b) : Good b 1613 := by
  change Good b (1613^1)
  apply checkNode prime_1613 (Or.inl rfl)
  change Factors (Good b) (2^1*807)
  refine factor (P:=Good b) (e:=1) (w:=807) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*269)
  refine factor (P:=Good b) (e:=1) (w:=269) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (269^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_269 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_269 (by omega)
  exact one _

private theorem good_1627 {b : ℕ} (_hb : 0≤b) : Good b 1627 := by
  change Good b (1627^1)
  apply checkNode prime_1627 (Or.inl rfl)
  change Factors (Good b) (2^2*407)
  refine factor (P:=Good b) (e:=2) (w:=407) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (11^1*37)
  refine factor (P:=Good b) (e:=1) (w:=37) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (37^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_37 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_37 (by omega)
  exact one _

private theorem good_1637 {b : ℕ} (hb : 3≤b) : Good b 1637 := by
  change Good b (1637^1)
  apply checkNode prime_1637 (Or.inl rfl)
  change Factors (Good b) (2^1*819)
  refine factor (P:=Good b) (e:=1) (w:=819) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*91)
  refine factor (P:=Good b) (e:=2) (w:=91) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (7^1*13)
  refine factor (P:=Good b) (e:=1) (w:=13) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (13^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  exact one _

private theorem good_1657 {b : ℕ} (_hb : 0≤b) : Good b 1657 := by
  change Good b (1657^1)
  apply checkNode prime_1657 (Or.inl rfl)
  change Factors (Good b) (2^1*829)
  refine factor (P:=Good b) (e:=1) (w:=829) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (829^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_829 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_829 (by omega)
  exact one _

private theorem good_1777 {b : ℕ} (_hb : 0≤b) : Good b 1777 := by
  change Good b (1777^1)
  apply checkNode prime_1777 (Or.inl rfl)
  change Factors (Good b) (2^1*889)
  refine factor (P:=Good b) (e:=1) (w:=889) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*127)
  refine factor (P:=Good b) (e:=1) (w:=127) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (127^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_127 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_127 (by omega)
  exact one _

private theorem good_1849 {b : ℕ} (hb : 43≤b) : Good b 1849 := by
  change Good b (43^2)
  apply checkNode prime_43 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*925)
  refine factor (P:=Good b) (e:=1) (w:=925) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^2*37)
  refine factor (P:=Good b) (e:=2) (w:=37) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_25 (by omega)
  change Factors (Good b) (37^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_37 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_37 (by omega)
  exact one _

private theorem good_1999 {b : ℕ} (hb : 5≤b) : Good b 1999 := by
  change Good b (1999^1)
  apply checkNode prime_1999 (Or.inl rfl)
  change Factors (Good b) (2^4*125)
  refine factor (P:=Good b) (e:=4) (w:=125) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^3*1)
  refine factor (P:=Good b) (e:=3) (w:=1) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_125 (by omega)
  exact one _

private theorem good_2081 {b : ℕ} (_hb : 0≤b) : Good b 2081 := by
  change Good b (2081^1)
  apply checkNode prime_2081 (Or.inl rfl)
  change Factors (Good b) (2^1*1041)
  refine factor (P:=Good b) (e:=1) (w:=1041) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*347)
  refine factor (P:=Good b) (e:=1) (w:=347) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (347^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_347 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_347 (by omega)
  exact one _

private theorem good_2113 {b : ℕ} (_hb : 0≤b) : Good b 2113 := by
  change Good b (2113^1)
  apply checkNode prime_2113 (Or.inl rfl)
  change Factors (Good b) (2^1*1057)
  refine factor (P:=Good b) (e:=1) (w:=1057) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*151)
  refine factor (P:=Good b) (e:=1) (w:=151) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (151^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_151 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_151 (by omega)
  exact one _

private theorem good_2187 {b : ℕ} (hb : 3≤b) : Good b 2187 := by
  change Good b (3^7)
  apply checkNode prime_3 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^2*547)
  refine factor (P:=Good b) (e:=2) (w:=547) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (547^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_547 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_547 (by omega)
  exact one _

private theorem good_2197 {b : ℕ} (hb : 13≤b) : Good b 2197 := by
  change Good b (13^3)
  apply checkNode prime_13 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*1099)
  refine factor (P:=Good b) (e:=1) (w:=1099) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*157)
  refine factor (P:=Good b) (e:=1) (w:=157) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (157^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_157 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_157 (by omega)
  exact one _

private theorem good_2203 {b : ℕ} (_hb : 0≤b) : Good b 2203 := by
  change Good b (2203^1)
  apply checkNode prime_2203 (Or.inl rfl)
  change Factors (Good b) (2^2*551)
  refine factor (P:=Good b) (e:=2) (w:=551) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (19^1*29)
  refine factor (P:=Good b) (e:=1) (w:=29) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  change Factors (Good b) (29^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_29 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_29 (by omega)
  exact one _

private theorem good_2237 {b : ℕ} (hb : 3≤b) : Good b 2237 := by
  change Good b (2237^1)
  apply checkNode prime_2237 (Or.inl rfl)
  change Factors (Good b) (2^1*1119)
  refine factor (P:=Good b) (e:=1) (w:=1119) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*373)
  refine factor (P:=Good b) (e:=1) (w:=373) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (373^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_373 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_373 (by omega)
  exact one _

private theorem good_2243 {b : ℕ} (hb : 3≤b) : Good b 2243 := by
  change Good b (2243^1)
  apply checkNode prime_2243 (Or.inl rfl)
  change Factors (Good b) (2^2*561)
  refine factor (P:=Good b) (e:=2) (w:=561) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*187)
  refine factor (P:=Good b) (e:=1) (w:=187) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (11^1*17)
  refine factor (P:=Good b) (e:=1) (w:=17) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (17^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  exact one _

private theorem good_2251 {b : ℕ} (_hb : 0≤b) : Good b 2251 := by
  change Good b (2251^1)
  apply checkNode prime_2251 (Or.inl rfl)
  change Factors (Good b) (2^2*563)
  refine factor (P:=Good b) (e:=2) (w:=563) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (563^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_563 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_563 (by omega)
  exact one _

private theorem good_2401 {b : ℕ} (hb : 7≤b) : Good b 2401 := by
  change Good b (7^4)
  apply checkNode prime_7 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*1201)
  refine factor (P:=Good b) (e:=1) (w:=1201) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (1201^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1201 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1201 (by omega)
  exact one _

private theorem good_2411 {b : ℕ} (hb : 3≤b) : Good b 2411 := by
  change Good b (2411^1)
  apply checkNode prime_2411 (Or.inl rfl)
  change Factors (Good b) (2^2*603)
  refine factor (P:=Good b) (e:=2) (w:=603) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*67)
  refine factor (P:=Good b) (e:=2) (w:=67) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (67^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_67 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_67 (by omega)
  exact one _

private theorem good_2467 {b : ℕ} (_hb : 0≤b) : Good b 2467 := by
  change Good b (2467^1)
  apply checkNode prime_2467 (Or.inl rfl)
  change Factors (Good b) (2^2*617)
  refine factor (P:=Good b) (e:=2) (w:=617) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (617^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_617 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_617 (by omega)
  exact one _

private theorem good_2731 {b : ℕ} (hb : 3≤b) : Good b 2731 := by
  change Good b (2731^1)
  apply checkNode prime_2731 (Or.inl rfl)
  change Factors (Good b) (2^2*683)
  refine factor (P:=Good b) (e:=2) (w:=683) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (683^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_683 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_683 (by omega)
  exact one _

private theorem good_2767 {b : ℕ} (_hb : 0≤b) : Good b 2767 := by
  change Good b (2767^1)
  apply checkNode prime_2767 (Or.inl rfl)
  change Factors (Good b) (2^4*173)
  refine factor (P:=Good b) (e:=4) (w:=173) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (173^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_173 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_173 (by omega)
  exact one _

private theorem good_2791 {b : ℕ} (hb : 5≤b) : Good b 2791 := by
  change Good b (2791^1)
  apply checkNode prime_2791 (Or.inl rfl)
  change Factors (Good b) (2^3*349)
  refine factor (P:=Good b) (e:=3) (w:=349) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (349^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_349 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_349 (by omega)
  exact one _

private theorem good_2833 {b : ℕ} (_hb : 0≤b) : Good b 2833 := by
  change Good b (2833^1)
  apply checkNode prime_2833 (Or.inl rfl)
  change Factors (Good b) (2^1*1417)
  refine factor (P:=Good b) (e:=1) (w:=1417) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (13^1*109)
  refine factor (P:=Good b) (e:=1) (w:=109) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (109^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_109 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_109 (by omega)
  exact one _

private theorem good_2857 {b : ℕ} (_hb : 0≤b) : Good b 2857 := by
  change Good b (2857^1)
  apply checkNode prime_2857 (Or.inl rfl)
  change Factors (Good b) (2^1*1429)
  refine factor (P:=Good b) (e:=1) (w:=1429) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (1429^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1429 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1429 (by omega)
  exact one _

private theorem good_2971 {b : ℕ} (_hb : 0≤b) : Good b 2971 := by
  change Good b (2971^1)
  apply checkNode prime_2971 (Or.inl rfl)
  change Factors (Good b) (2^2*743)
  refine factor (P:=Good b) (e:=2) (w:=743) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (743^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_743 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_743 (by omega)
  exact one _

private theorem good_3067 {b : ℕ} (_hb : 0≤b) : Good b 3067 := by
  change Good b (3067^1)
  apply checkNode prime_3067 (Or.inl rfl)
  change Factors (Good b) (2^2*767)
  refine factor (P:=Good b) (e:=2) (w:=767) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (13^1*59)
  refine factor (P:=Good b) (e:=1) (w:=59) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (59^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_59 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_59 (by omega)
  exact one _

private theorem good_3125 {b : ℕ} (hb : 5≤b) : Good b 3125 := by
  change Good b (5^5)
  apply checkNode prime_5 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*1563)
  refine factor (P:=Good b) (e:=1) (w:=1563) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*521)
  refine factor (P:=Good b) (e:=1) (w:=521) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (521^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_521 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_521 (by omega)
  exact one _

private theorem good_3391 {b : ℕ} (hb : 3≤b) : Good b 3391 := by
  change Good b (3391^1)
  apply checkNode prime_3391 (Or.inl rfl)
  change Factors (Good b) (2^6*53)
  refine factor (P:=Good b) (e:=6) (w:=53) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (53^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_53 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_53 (by omega)
  exact one _

private theorem good_3583 {b : ℕ} (_hb : 0≤b) : Good b 3583 := by
  change Good b (3583^1)
  apply checkNode prime_3583 (Or.inl rfl)
  change Factors (Good b) (2^9*7)
  refine factor (P:=Good b) (e:=9) (w:=7) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  exact one _

private theorem good_3637 {b : ℕ} (hb : 3≤b) : Good b 3637 := by
  change Good b (3637^1)
  apply checkNode prime_3637 (Or.inl rfl)
  change Factors (Good b) (2^1*1819)
  refine factor (P:=Good b) (e:=1) (w:=1819) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (17^1*107)
  refine factor (P:=Good b) (e:=1) (w:=107) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  change Factors (Good b) (107^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_107 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_107 (by omega)
  exact one _

private theorem good_3833 {b : ℕ} (hb : 3≤b) : Good b 3833 := by
  change Good b (3833^1)
  apply checkNode prime_3833 (Or.inl rfl)
  change Factors (Good b) (2^1*1917)
  refine factor (P:=Good b) (e:=1) (w:=1917) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^3*71)
  refine factor (P:=Good b) (e:=3) (w:=71) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_27 (by omega)
  change Factors (Good b) (71^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_71 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_71 (by omega)
  exact one _

private theorem good_3917 {b : ℕ} (_hb : 0≤b) : Good b 3917 := by
  change Good b (3917^1)
  apply checkNode prime_3917 (Or.inl rfl)
  change Factors (Good b) (2^1*1959)
  refine factor (P:=Good b) (e:=1) (w:=1959) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*653)
  refine factor (P:=Good b) (e:=1) (w:=653) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (653^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_653 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_653 (by omega)
  exact one _

private theorem good_4051 {b : ℕ} (hb : 13≤b) : Good b 4051 := by
  change Good b (4051^1)
  apply checkNode prime_4051 (Or.inl rfl)
  change Factors (Good b) (2^2*1013)
  refine factor (P:=Good b) (e:=2) (w:=1013) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (1013^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1013 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1013 (by omega)
  exact one _

private theorem good_4913 {b : ℕ} (hb : 17≤b) : Good b 4913 := by
  change Good b (17^3)
  apply checkNode prime_17 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*2457)
  refine factor (P:=Good b) (e:=1) (w:=2457) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^3*91)
  refine factor (P:=Good b) (e:=3) (w:=91) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_27 (by omega)
  change Factors (Good b) (7^1*13)
  refine factor (P:=Good b) (e:=1) (w:=13) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (13^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  exact one _

private theorem good_4933 {b : ℕ} (_hb : 0≤b) : Good b 4933 := by
  change Good b (4933^1)
  apply checkNode prime_4933 (Or.inl rfl)
  change Factors (Good b) (2^1*2467)
  refine factor (P:=Good b) (e:=1) (w:=2467) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (2467^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_2467 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2467 (by omega)
  exact one _

private theorem good_5153 {b : ℕ} (_hb : 0≤b) : Good b 5153 := by
  change Good b (5153^1)
  apply checkNode prime_5153 (Or.inl rfl)
  change Factors (Good b) (2^1*2577)
  refine factor (P:=Good b) (e:=1) (w:=2577) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*859)
  refine factor (P:=Good b) (e:=1) (w:=859) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (859^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_859 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_859 (by omega)
  exact one _

private theorem good_5167 {b : ℕ} (hb : 3≤b) : Good b 5167 := by
  change Good b (5167^1)
  apply checkNode prime_5167 (Or.inl rfl)
  change Factors (Good b) (2^4*323)
  refine factor (P:=Good b) (e:=4) (w:=323) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (17^1*19)
  refine factor (P:=Good b) (e:=1) (w:=19) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  change Factors (Good b) (19^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  exact one _

private theorem good_5281 {b : ℕ} (_hb : 0≤b) : Good b 5281 := by
  change Good b (5281^1)
  apply checkNode prime_5281 (Or.inl rfl)
  change Factors (Good b) (2^1*2641)
  refine factor (P:=Good b) (e:=1) (w:=2641) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (19^1*139)
  refine factor (P:=Good b) (e:=1) (w:=139) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  change Factors (Good b) (139^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_139 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_139 (by omega)
  exact one _

private theorem good_5419 {b : ℕ} (hb : 3≤b) : Good b 5419 := by
  change Good b (5419^1)
  apply checkNode prime_5419 (Or.inl rfl)
  change Factors (Good b) (2^2*1355)
  refine factor (P:=Good b) (e:=2) (w:=1355) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*271)
  refine factor (P:=Good b) (e:=1) (w:=271) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (271^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_271 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_271 (by omega)
  exact one _

private theorem good_5581 {b : ℕ} (hb : 5≤b) : Good b 5581 := by
  change Good b (5581^1)
  apply checkNode prime_5581 (Or.inl rfl)
  change Factors (Good b) (2^1*2791)
  refine factor (P:=Good b) (e:=1) (w:=2791) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (2791^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_2791 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2791 (by omega)
  exact one _

private theorem good_5749 {b : ℕ} (hb : 5≤b) : Good b 5749 := by
  change Good b (5749^1)
  apply checkNode prime_5749 (Or.inl rfl)
  change Factors (Good b) (2^1*2875)
  refine factor (P:=Good b) (e:=1) (w:=2875) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^3*23)
  refine factor (P:=Good b) (e:=3) (w:=23) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_125 (by omega)
  change Factors (Good b) (23^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_23 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_23 (by omega)
  exact one _

private theorem good_5801 {b : ℕ} (hb : 11≤b) : Good b 5801 := by
  change Good b (5801^1)
  apply checkNode prime_5801 (Or.inl rfl)
  change Factors (Good b) (2^1*2901)
  refine factor (P:=Good b) (e:=1) (w:=2901) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*967)
  refine factor (P:=Good b) (e:=1) (w:=967) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (967^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_967 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_967 (by omega)
  exact one _

private theorem good_6529 {b : ℕ} (_hb : 0≤b) : Good b 6529 := by
  change Good b (6529^1)
  apply checkNode prime_6529 (Or.inl rfl)
  change Factors (Good b) (2^1*3265)
  refine factor (P:=Good b) (e:=1) (w:=3265) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*653)
  refine factor (P:=Good b) (e:=1) (w:=653) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (653^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_653 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_653 (by omega)
  exact one _

private theorem good_6859 {b : ℕ} (hb : 19≤b) : Good b 6859 := by
  change Good b (19^3)
  apply checkNode prime_19 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^2*1715)
  refine factor (P:=Good b) (e:=2) (w:=1715) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*343)
  refine factor (P:=Good b) (e:=1) (w:=343) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (7^3*1)
  refine factor (P:=Good b) (e:=3) (w:=1) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_343 (by omega)
  exact one _

private theorem good_7321 {b : ℕ} (_hb : 0≤b) : Good b 7321 := by
  change Good b (7321^1)
  apply checkNode prime_7321 (Or.inl rfl)
  change Factors (Good b) (2^1*3661)
  refine factor (P:=Good b) (e:=1) (w:=3661) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*523)
  refine factor (P:=Good b) (e:=1) (w:=523) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (523^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_523 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_523 (by omega)
  exact one _

private theorem good_8101 {b : ℕ} (hb : 13≤b) : Good b 8101 := by
  change Good b (8101^1)
  apply checkNode prime_8101 (Or.inl rfl)
  change Factors (Good b) (2^1*4051)
  refine factor (P:=Good b) (e:=1) (w:=4051) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (4051^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_4051 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_4051 (by omega)
  exact one _

private theorem good_8269 {b : ℕ} (hb : 3≤b) : Good b 8269 := by
  change Good b (8269^1)
  apply checkNode prime_8269 (Or.inl rfl)
  change Factors (Good b) (2^1*4135)
  refine factor (P:=Good b) (e:=1) (w:=4135) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*827)
  refine factor (P:=Good b) (e:=1) (w:=827) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (827^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_827 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_827 (by omega)
  exact one _

private theorem good_8387 {b : ℕ} (hb : 3≤b) : Good b 8387 := by
  change Good b (8387^1)
  apply checkNode prime_8387 (Or.inl rfl)
  change Factors (Good b) (2^2*2097)
  refine factor (P:=Good b) (e:=2) (w:=2097) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*233)
  refine factor (P:=Good b) (e:=2) (w:=233) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (233^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_233 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_233 (by omega)
  exact one _

private theorem good_8501 {b : ℕ} (_hb : 0≤b) : Good b 8501 := by
  change Good b (8501^1)
  apply checkNode prime_8501 (Or.inl rfl)
  change Factors (Good b) (2^1*4251)
  refine factor (P:=Good b) (e:=1) (w:=4251) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*1417)
  refine factor (P:=Good b) (e:=1) (w:=1417) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (13^1*109)
  refine factor (P:=Good b) (e:=1) (w:=109) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (109^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_109 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_109 (by omega)
  exact one _

private theorem good_8681 {b : ℕ} (_hb : 0≤b) : Good b 8681 := by
  change Good b (8681^1)
  apply checkNode prime_8681 (Or.inl rfl)
  change Factors (Good b) (2^1*4341)
  refine factor (P:=Good b) (e:=1) (w:=4341) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*1447)
  refine factor (P:=Good b) (e:=1) (w:=1447) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (1447^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1447 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1447 (by omega)
  exact one _

private theorem good_9161 {b : ℕ} (hb : 3≤b) : Good b 9161 := by
  change Good b (9161^1)
  apply checkNode prime_9161 (Or.inl rfl)
  change Factors (Good b) (2^1*4581)
  refine factor (P:=Good b) (e:=1) (w:=4581) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*509)
  refine factor (P:=Good b) (e:=2) (w:=509) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (509^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_509 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_509 (by omega)
  exact one _

private theorem good_9293 {b : ℕ} (hb : 5≤b) : Good b 9293 := by
  change Good b (9293^1)
  apply checkNode prime_9293 (Or.inl rfl)
  change Factors (Good b) (2^1*4647)
  refine factor (P:=Good b) (e:=1) (w:=4647) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*1549)
  refine factor (P:=Good b) (e:=1) (w:=1549) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (1549^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1549 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1549 (by omega)
  exact one _

private theorem good_9967 {b : ℕ} (hb : 3≤b) : Good b 9967 := by
  change Good b (9967^1)
  apply checkNode prime_9967 (Or.inl rfl)
  change Factors (Good b) (2^4*623)
  refine factor (P:=Good b) (e:=4) (w:=623) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*89)
  refine factor (P:=Good b) (e:=1) (w:=89) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (89^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_89 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_89 (by omega)
  exact one _

private theorem good_10039 {b : ℕ} (hb : 3≤b) : Good b 10039 := by
  change Good b (10039^1)
  apply checkNode prime_10039 (Or.inl rfl)
  change Factors (Good b) (2^3*1255)
  refine factor (P:=Good b) (e:=3) (w:=1255) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*251)
  refine factor (P:=Good b) (e:=1) (w:=251) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (251^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_251 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_251 (by omega)
  exact one _

private theorem good_10429 {b : ℕ} (hb : 5≤b) : Good b 10429 := by
  change Good b (10429^1)
  apply checkNode prime_10429 (Or.inl rfl)
  change Factors (Good b) (2^1*5215)
  refine factor (P:=Good b) (e:=1) (w:=5215) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*1043)
  refine factor (P:=Good b) (e:=1) (w:=1043) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (7^1*149)
  refine factor (P:=Good b) (e:=1) (w:=149) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (149^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_149 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_149 (by omega)
  exact one _

private theorem good_11093 {b : ℕ} (hb : 43≤b) : Good b 11093 := by
  change Good b (11093^1)
  apply checkNode prime_11093 (Or.inl rfl)
  change Factors (Good b) (2^1*5547)
  refine factor (P:=Good b) (e:=1) (w:=5547) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*1849)
  refine factor (P:=Good b) (e:=1) (w:=1849) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (43^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_43 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1849 (by omega)
  exact one _

private theorem good_11489 {b : ℕ} (_hb : 0≤b) : Good b 11489 := by
  change Good b (11489^1)
  apply checkNode prime_11489 (Or.inl rfl)
  change Factors (Good b) (2^1*5745)
  refine factor (P:=Good b) (e:=1) (w:=5745) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*1915)
  refine factor (P:=Good b) (e:=1) (w:=1915) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (5^1*383)
  refine factor (P:=Good b) (e:=1) (w:=383) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (383^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_383 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_383 (by omega)
  exact one _

private theorem good_11939 {b : ℕ} (hb : 5≤b) : Good b 11939 := by
  change Good b (11939^1)
  apply checkNode prime_11939 (Or.inl rfl)
  change Factors (Good b) (2^2*2985)
  refine factor (P:=Good b) (e:=2) (w:=2985) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*995)
  refine factor (P:=Good b) (e:=1) (w:=995) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (5^1*199)
  refine factor (P:=Good b) (e:=1) (w:=199) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (199^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_199 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_199 (by omega)
  exact one _

private theorem good_12167 {b : ℕ} (hb : 23≤b) : Good b 12167 := by
  change Good b (23^3)
  apply checkNode prime_23 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^3*1521)
  refine factor (P:=Good b) (e:=3) (w:=1521) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*169)
  refine factor (P:=Good b) (e:=2) (w:=169) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (13^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_169 (by omega)
  exact one _

private theorem good_13159 {b : ℕ} (_hb : 0≤b) : Good b 13159 := by
  change Good b (13159^1)
  apply checkNode prime_13159 (Or.inl rfl)
  change Factors (Good b) (2^3*1645)
  refine factor (P:=Good b) (e:=3) (w:=1645) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*329)
  refine factor (P:=Good b) (e:=1) (w:=329) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (7^1*47)
  refine factor (P:=Good b) (e:=1) (w:=47) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (47^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_47 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_47 (by omega)
  exact one _

private theorem good_13421 {b : ℕ} (hb : 3≤b) : Good b 13421 := by
  change Good b (13421^1)
  apply checkNode prime_13421 (Or.inl rfl)
  change Factors (Good b) (2^1*6711)
  refine factor (P:=Good b) (e:=1) (w:=6711) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*2237)
  refine factor (P:=Good b) (e:=1) (w:=2237) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (2237^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_2237 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2237 (by omega)
  exact one _

private theorem good_13709 {b : ℕ} (_hb : 0≤b) : Good b 13709 := by
  change Good b (13709^1)
  apply checkNode prime_13709 (Or.inl rfl)
  change Factors (Good b) (2^1*6855)
  refine factor (P:=Good b) (e:=1) (w:=6855) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*2285)
  refine factor (P:=Good b) (e:=1) (w:=2285) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (5^1*457)
  refine factor (P:=Good b) (e:=1) (w:=457) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (457^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_457 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_457 (by omega)
  exact one _

private theorem good_14197 {b : ℕ} (_hb : 0≤b) : Good b 14197 := by
  change Good b (14197^1)
  apply checkNode prime_14197 (Or.inl rfl)
  change Factors (Good b) (2^1*7099)
  refine factor (P:=Good b) (e:=1) (w:=7099) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (31^1*229)
  refine factor (P:=Good b) (e:=1) (w:=229) prime_31 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_31 (by omega)
  change Factors (Good b) (229^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_229 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_229 (by omega)
  exact one _

private theorem good_14281 {b : ℕ} (hb : 7≤b) : Good b 14281 := by
  change Good b (14281^1)
  apply checkNode prime_14281 (Or.inl rfl)
  change Factors (Good b) (2^1*7141)
  refine factor (P:=Good b) (e:=1) (w:=7141) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (37^1*193)
  refine factor (P:=Good b) (e:=1) (w:=193) prime_37 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_37 (by omega)
  change Factors (Good b) (193^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_193 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_193 (by omega)
  exact one _

private theorem good_14303 {b : ℕ} (hb : 5≤b) : Good b 14303 := by
  change Good b (14303^1)
  apply checkNode prime_14303 (Or.inl rfl)
  change Factors (Good b) (2^5*447)
  refine factor (P:=Good b) (e:=5) (w:=447) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*149)
  refine factor (P:=Good b) (e:=1) (w:=149) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (149^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_149 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_149 (by omega)
  exact one _

private theorem good_14449 {b : ℕ} (hb : 17≤b) : Good b 14449 := by
  change Good b (14449^1)
  apply checkNode prime_14449 (Or.inl rfl)
  change Factors (Good b) (2^1*7225)
  refine factor (P:=Good b) (e:=1) (w:=7225) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^2*289)
  refine factor (P:=Good b) (e:=2) (w:=289) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_25 (by omega)
  change Factors (Good b) (17^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_289 (by omega)
  exact one _

private theorem good_14641 {b : ℕ} (hb : 11≤b) : Good b 14641 := by
  change Good b (11^4)
  apply checkNode prime_11 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*7321)
  refine factor (P:=Good b) (e:=1) (w:=7321) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7321^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_7321 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7321 (by omega)
  exact one _

private theorem good_15391 {b : ℕ} (_hb : 0≤b) : Good b 15391 := by
  change Good b (15391^1)
  apply checkNode prime_15391 (Or.inl rfl)
  change Factors (Good b) (2^5*481)
  refine factor (P:=Good b) (e:=5) (w:=481) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (13^1*37)
  refine factor (P:=Good b) (e:=1) (w:=37) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (37^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_37 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_37 (by omega)
  exact one _

private theorem good_15625 {b : ℕ} (hb : 5≤b) : Good b 15625 := by
  change Good b (5^6)
  apply checkNode prime_5 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*7813)
  refine factor (P:=Good b) (e:=1) (w:=7813) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (13^1*601)
  refine factor (P:=Good b) (e:=1) (w:=601) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (601^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_601 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_601 (by omega)
  exact one _

private theorem good_16807 {b : ℕ} (hb : 7≤b) : Good b 16807 := by
  change Good b (7^5)
  apply checkNode prime_7 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^3*2101)
  refine factor (P:=Good b) (e:=3) (w:=2101) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (11^1*191)
  refine factor (P:=Good b) (e:=1) (w:=191) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (191^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_191 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_191 (by omega)
  exact one _

private theorem good_18401 {b : ℕ} (_hb : 0≤b) : Good b 18401 := by
  change Good b (18401^1)
  apply checkNode prime_18401 (Or.inl rfl)
  change Factors (Good b) (2^1*9201)
  refine factor (P:=Good b) (e:=1) (w:=9201) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*3067)
  refine factor (P:=Good b) (e:=1) (w:=3067) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (3067^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_3067 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3067 (by omega)
  exact one _

private theorem good_20809 {b : ℕ} (_hb : 0≤b) : Good b 20809 := by
  change Good b (20809^1)
  apply checkNode prime_20809 (Or.inl rfl)
  change Factors (Good b) (2^1*10405)
  refine factor (P:=Good b) (e:=1) (w:=10405) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*2081)
  refine factor (P:=Good b) (e:=1) (w:=2081) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (2081^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_2081 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2081 (by omega)
  exact one _

private theorem good_20857 {b : ℕ} (hb : 5≤b) : Good b 20857 := by
  change Good b (20857^1)
  apply checkNode prime_20857 (Or.inl rfl)
  change Factors (Good b) (2^1*10429)
  refine factor (P:=Good b) (e:=1) (w:=10429) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (10429^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_10429 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_10429 (by omega)
  exact one _

private theorem good_21803 {b : ℕ} (_hb : 0≤b) : Good b 21803 := by
  change Good b (21803^1)
  apply checkNode prime_21803 (Or.inl rfl)
  change Factors (Good b) (2^2*5451)
  refine factor (P:=Good b) (e:=2) (w:=5451) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*1817)
  refine factor (P:=Good b) (e:=1) (w:=1817) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (23^1*79)
  refine factor (P:=Good b) (e:=1) (w:=79) prime_23 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_23 (by omega)
  change Factors (Good b) (79^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_79 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_79 (by omega)
  exact one _

private theorem good_21821 {b : ℕ} (hb : 3≤b) : Good b 21821 := by
  change Good b (21821^1)
  apply checkNode prime_21821 (Or.inl rfl)
  change Factors (Good b) (2^1*10911)
  refine factor (P:=Good b) (e:=1) (w:=10911) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*3637)
  refine factor (P:=Good b) (e:=1) (w:=3637) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (3637^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_3637 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3637 (by omega)
  exact one _

private theorem good_22079 {b : ℕ} (_hb : 0≤b) : Good b 22079 := by
  change Good b (22079^1)
  apply checkNode prime_22079 (Or.inl rfl)
  change Factors (Good b) (2^6*345)
  refine factor (P:=Good b) (e:=6) (w:=345) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*115)
  refine factor (P:=Good b) (e:=1) (w:=115) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (5^1*23)
  refine factor (P:=Good b) (e:=1) (w:=23) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (23^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_23 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_23 (by omega)
  exact one _

private theorem good_24389 {b : ℕ} (hb : 29≤b) : Good b 24389 := by
  change Good b (29^3)
  apply checkNode prime_29 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*12195)
  refine factor (P:=Good b) (e:=1) (w:=12195) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*1355)
  refine factor (P:=Good b) (e:=2) (w:=1355) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (5^1*271)
  refine factor (P:=Good b) (e:=1) (w:=271) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (271^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_271 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_271 (by omega)
  exact one _

private theorem good_26317 {b : ℕ} (_hb : 0≤b) : Good b 26317 := by
  change Good b (26317^1)
  apply checkNode prime_26317 (Or.inl rfl)
  change Factors (Good b) (2^1*13159)
  refine factor (P:=Good b) (e:=1) (w:=13159) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (13159^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_13159 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13159 (by omega)
  exact one _

private theorem good_27127 {b : ℕ} (hb : 3≤b) : Good b 27127 := by
  change Good b (27127^1)
  apply checkNode prime_27127 (Or.inl rfl)
  change Factors (Good b) (2^3*3391)
  refine factor (P:=Good b) (e:=3) (w:=3391) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3391^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_3391 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3391 (by omega)
  exact one _

private theorem good_27919 {b : ℕ} (hb : 5≤b) : Good b 27919 := by
  change Good b (27919^1)
  apply checkNode prime_27919 (Or.inl rfl)
  change Factors (Good b) (2^4*1745)
  refine factor (P:=Good b) (e:=4) (w:=1745) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*349)
  refine factor (P:=Good b) (e:=1) (w:=349) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (349^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_349 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_349 (by omega)
  exact one _

private theorem good_28393 {b : ℕ} (_hb : 0≤b) : Good b 28393 := by
  change Good b (28393^1)
  apply checkNode prime_28393 (Or.inl rfl)
  change Factors (Good b) (2^1*14197)
  refine factor (P:=Good b) (e:=1) (w:=14197) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (14197^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_14197 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_14197 (by omega)
  exact one _

private theorem good_28561 {b : ℕ} (hb : 13≤b) : Good b 28561 := by
  change Good b (13^4)
  apply checkNode prime_13 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*14281)
  refine factor (P:=Good b) (e:=1) (w:=14281) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (14281^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_14281 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_14281 (by omega)
  exact one _

private theorem good_29327 {b : ℕ} (_hb : 0≤b) : Good b 29327 := by
  change Good b (29327^1)
  apply checkNode prime_29327 (Or.inl rfl)
  change Factors (Good b) (2^4*1833)
  refine factor (P:=Good b) (e:=4) (w:=1833) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*611)
  refine factor (P:=Good b) (e:=1) (w:=611) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (13^1*47)
  refine factor (P:=Good b) (e:=1) (w:=47) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (47^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_47 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_47 (by omega)
  exact one _

private theorem good_29791 {b : ℕ} (hb : 31≤b) : Good b 29791 := by
  change Good b (31^3)
  apply checkNode prime_31 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^5*931)
  refine factor (P:=Good b) (e:=5) (w:=931) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^2*19)
  refine factor (P:=Good b) (e:=2) (w:=19) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_49 (by omega)
  change Factors (Good b) (19^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  exact one _

private theorem good_30269 {b : ℕ} (hb : 3≤b) : Good b 30269 := by
  change Good b (30269^1)
  apply checkNode prime_30269 (Or.inl rfl)
  change Factors (Good b) (2^1*15135)
  refine factor (P:=Good b) (e:=1) (w:=15135) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*5045)
  refine factor (P:=Good b) (e:=1) (w:=5045) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (5^1*1009)
  refine factor (P:=Good b) (e:=1) (w:=1009) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (1009^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1009 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1009 (by omega)
  exact one _

private theorem good_30781 {b : ℕ} (_hb : 0≤b) : Good b 30781 := by
  change Good b (30781^1)
  apply checkNode prime_30781 (Or.inl rfl)
  change Factors (Good b) (2^1*15391)
  refine factor (P:=Good b) (e:=1) (w:=15391) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (15391^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_15391 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_15391 (by omega)
  exact one _

private theorem good_30841 {b : ℕ} (_hb : 0≤b) : Good b 30841 := by
  change Good b (30841^1)
  apply checkNode prime_30841 (Or.inl rfl)
  change Factors (Good b) (2^1*15421)
  refine factor (P:=Good b) (e:=1) (w:=15421) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*2203)
  refine factor (P:=Good b) (e:=1) (w:=2203) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (2203^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_2203 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2203 (by omega)
  exact one _

private theorem good_34607 {b : ℕ} (_hb : 0≤b) : Good b 34607 := by
  change Good b (34607^1)
  apply checkNode prime_34607 (Or.inl rfl)
  change Factors (Good b) (2^4*2163)
  refine factor (P:=Good b) (e:=4) (w:=2163) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*721)
  refine factor (P:=Good b) (e:=1) (w:=721) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (7^1*103)
  refine factor (P:=Good b) (e:=1) (w:=103) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (103^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_103 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_103 (by omega)
  exact one _

private theorem good_37171 {b : ℕ} (hb : 5≤b) : Good b 37171 := by
  change Good b (37171^1)
  apply checkNode prime_37171 (Or.inl rfl)
  change Factors (Good b) (2^2*9293)
  refine factor (P:=Good b) (e:=2) (w:=9293) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (9293^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_9293 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9293 (by omega)
  exact one _

private theorem good_38737 {b : ℕ} (_hb : 0≤b) : Good b 38737 := by
  change Good b (38737^1)
  apply checkNode prime_38737 (Or.inl rfl)
  change Factors (Good b) (2^1*19369)
  refine factor (P:=Good b) (e:=1) (w:=19369) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*2767)
  refine factor (P:=Good b) (e:=1) (w:=2767) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (2767^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_2767 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2767 (by omega)
  exact one _

private theorem good_41617 {b : ℕ} (_hb : 0≤b) : Good b 41617 := by
  change Good b (41617^1)
  apply checkNode prime_41617 (Or.inl rfl)
  change Factors (Good b) (2^1*20809)
  refine factor (P:=Good b) (e:=1) (w:=20809) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (20809^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_20809 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_20809 (by omega)
  exact one _

private theorem good_41761 {b : ℕ} (_hb : 0≤b) : Good b 41761 := by
  change Good b (41761^1)
  apply checkNode prime_41761 (Or.inl rfl)
  change Factors (Good b) (2^1*20881)
  refine factor (P:=Good b) (e:=1) (w:=20881) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*2983)
  refine factor (P:=Good b) (e:=1) (w:=2983) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (19^1*157)
  refine factor (P:=Good b) (e:=1) (w:=157) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  change Factors (Good b) (157^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_157 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_157 (by omega)
  exact one _

private theorem good_43331 {b : ℕ} (_hb : 0≤b) : Good b 43331 := by
  change Good b (43331^1)
  apply checkNode prime_43331 (Or.inl rfl)
  change Factors (Good b) (2^2*10833)
  refine factor (P:=Good b) (e:=2) (w:=10833) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*3611)
  refine factor (P:=Good b) (e:=1) (w:=3611) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (23^1*157)
  refine factor (P:=Good b) (e:=1) (w:=157) prime_23 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_23 (by omega)
  change Factors (Good b) (157^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_157 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_157 (by omega)
  exact one _

private theorem good_43691 {b : ℕ} (_hb : 0≤b) : Good b 43691 := by
  change Good b (43691^1)
  apply checkNode prime_43691 (Or.inl rfl)
  change Factors (Good b) (2^2*10923)
  refine factor (P:=Good b) (e:=2) (w:=10923) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*3641)
  refine factor (P:=Good b) (e:=1) (w:=3641) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (11^1*331)
  refine factor (P:=Good b) (e:=1) (w:=331) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (331^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_331 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_331 (by omega)
  exact one _

private theorem good_44371 {b : ℕ} (hb : 43≤b) : Good b 44371 := by
  change Good b (44371^1)
  apply checkNode prime_44371 (Or.inl rfl)
  change Factors (Good b) (2^2*11093)
  refine factor (P:=Good b) (e:=2) (w:=11093) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (11093^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_11093 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11093 (by omega)
  exact one _

private theorem good_48479 {b : ℕ} (hb : 3≤b) : Good b 48479 := by
  change Good b (48479^1)
  apply checkNode prime_48479 (Or.inl rfl)
  change Factors (Good b) (2^5*1515)
  refine factor (P:=Good b) (e:=5) (w:=1515) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*505)
  refine factor (P:=Good b) (e:=1) (w:=505) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (5^1*101)
  refine factor (P:=Good b) (e:=1) (w:=101) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (101^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_101 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_101 (by omega)
  exact one _

private theorem good_49477 {b : ℕ} (_hb : 0≤b) : Good b 49477 := by
  change Good b (49477^1)
  apply checkNode prime_49477 (Or.inl rfl)
  change Factors (Good b) (2^1*24739)
  refine factor (P:=Good b) (e:=1) (w:=24739) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (11^1*2249)
  refine factor (P:=Good b) (e:=1) (w:=2249) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (13^1*173)
  refine factor (P:=Good b) (e:=1) (w:=173) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (173^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_173 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_173 (by omega)
  exact one _

private theorem good_49939 {b : ℕ} (_hb : 0≤b) : Good b 49939 := by
  change Good b (49939^1)
  apply checkNode prime_49939 (Or.inl rfl)
  change Factors (Good b) (2^2*12485)
  refine factor (P:=Good b) (e:=2) (w:=12485) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*2497)
  refine factor (P:=Good b) (e:=1) (w:=2497) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (11^1*227)
  refine factor (P:=Good b) (e:=1) (w:=227) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (227^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_227 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_227 (by omega)
  exact one _

private theorem good_55837 {b : ℕ} (hb : 5≤b) : Good b 55837 := by
  change Good b (55837^1)
  apply checkNode prime_55837 (Or.inl rfl)
  change Factors (Good b) (2^1*27919)
  refine factor (P:=Good b) (e:=1) (w:=27919) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (27919^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_27919 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_27919 (by omega)
  exact one _

private theorem good_61561 {b : ℕ} (_hb : 0≤b) : Good b 61561 := by
  change Good b (61561^1)
  apply checkNode prime_61561 (Or.inl rfl)
  change Factors (Good b) (2^1*30781)
  refine factor (P:=Good b) (e:=1) (w:=30781) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (30781^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_30781 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_30781 (by omega)
  exact one _

private theorem good_61681 {b : ℕ} (_hb : 0≤b) : Good b 61681 := by
  change Good b (61681^1)
  apply checkNode prime_61681 (Or.inl rfl)
  change Factors (Good b) (2^1*30841)
  refine factor (P:=Good b) (e:=1) (w:=30841) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (30841^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_30841 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_30841 (by omega)
  exact one _

private theorem good_65537 {b : ℕ} (hb : 3≤b) : Good b 65537 := by
  change Good b (65537^1)
  apply checkNode prime_65537 (Or.inl rfl)
  change Factors (Good b) (2^1*32769)
  refine factor (P:=Good b) (e:=1) (w:=32769) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*3641)
  refine factor (P:=Good b) (e:=2) (w:=3641) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (11^1*331)
  refine factor (P:=Good b) (e:=1) (w:=331) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (331^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_331 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_331 (by omega)
  exact one _

private theorem good_66467 {b : ℕ} (_hb : 0≤b) : Good b 66467 := by
  change Good b (66467^1)
  apply checkNode prime_66467 (Or.inl rfl)
  change Factors (Good b) (2^2*16617)
  refine factor (P:=Good b) (e:=2) (w:=16617) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*5539)
  refine factor (P:=Good b) (e:=1) (w:=5539) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (29^1*191)
  refine factor (P:=Good b) (e:=1) (w:=191) prime_29 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_29 (by omega)
  change Factors (Good b) (191^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_191 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_191 (by omega)
  exact one _

private theorem good_67759 {b : ℕ} (hb : 11≤b) : Good b 67759 := by
  change Good b (67759^1)
  apply checkNode prime_67759 (Or.inl rfl)
  change Factors (Good b) (2^4*4235)
  refine factor (P:=Good b) (e:=4) (w:=4235) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*847)
  refine factor (P:=Good b) (e:=1) (w:=847) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (7^1*121)
  refine factor (P:=Good b) (e:=1) (w:=121) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (11^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_121 (by omega)
  exact one _

private theorem good_78125 {b : ℕ} (hb : 5≤b) : Good b 78125 := by
  change Good b (5^7)
  apply checkNode prime_5 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*39063)
  refine factor (P:=Good b) (e:=1) (w:=39063) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*13021)
  refine factor (P:=Good b) (e:=1) (w:=13021) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (29^1*449)
  refine factor (P:=Good b) (e:=1) (w:=449) prime_29 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_29 (by omega)
  change Factors (Good b) (449^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_449 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_449 (by omega)
  exact one _

private theorem good_83233 {b : ℕ} (_hb : 0≤b) : Good b 83233 := by
  change Good b (83233^1)
  apply checkNode prime_83233 (Or.inl rfl)
  change Factors (Good b) (2^1*41617)
  refine factor (P:=Good b) (e:=1) (w:=41617) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (41617^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_41617 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_41617 (by omega)
  exact one _

private theorem good_83521 {b : ℕ} (hb : 17≤b) : Good b 83521 := by
  change Good b (17^4)
  apply checkNode prime_17 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*41761)
  refine factor (P:=Good b) (e:=1) (w:=41761) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (41761^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_41761 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_41761 (by omega)
  exact one _

private theorem good_86171 {b : ℕ} (_hb : 0≤b) : Good b 86171 := by
  change Good b (86171^1)
  apply checkNode prime_86171 (Or.inl rfl)
  change Factors (Good b) (2^2*21543)
  refine factor (P:=Good b) (e:=2) (w:=21543) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*7181)
  refine factor (P:=Good b) (e:=1) (w:=7181) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (43^1*167)
  refine factor (P:=Good b) (e:=1) (w:=167) prime_43 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43 (by omega)
  change Factors (Good b) (167^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_167 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_167 (by omega)
  exact one _

private theorem good_87211 {b : ℕ} (_hb : 0≤b) : Good b 87211 := by
  change Good b (87211^1)
  apply checkNode prime_87211 (Or.inl rfl)
  change Factors (Good b) (2^2*21803)
  refine factor (P:=Good b) (e:=2) (w:=21803) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (21803^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_21803 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_21803 (by omega)
  exact one _

private theorem good_99877 {b : ℕ} (_hb : 0≤b) : Good b 99877 := by
  change Good b (99877^1)
  apply checkNode prime_99877 (Or.inl rfl)
  change Factors (Good b) (2^1*49939)
  refine factor (P:=Good b) (e:=1) (w:=49939) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (49939^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_49939 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_49939 (by omega)
  exact one _

private theorem good_117307 {b : ℕ} (_hb : 0≤b) : Good b 117307 := by
  change Good b (117307^1)
  apply checkNode prime_117307 (Or.inl rfl)
  change Factors (Good b) (2^2*29327)
  refine factor (P:=Good b) (e:=2) (w:=29327) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (29327^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_29327 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_29327 (by omega)
  exact one _

private theorem good_117649 {b : ℕ} (hb : 7≤b) : Good b 117649 := by
  change Good b (7^6)
  apply checkNode prime_7 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*58825)
  refine factor (P:=Good b) (e:=1) (w:=58825) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^2*2353)
  refine factor (P:=Good b) (e:=2) (w:=2353) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_25 (by omega)
  change Factors (Good b) (13^1*181)
  refine factor (P:=Good b) (e:=1) (w:=181) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (181^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_181 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_181 (by omega)
  exact one _

private theorem good_123121 {b : ℕ} (_hb : 0≤b) : Good b 123121 := by
  change Good b (123121^1)
  apply checkNode prime_123121 (Or.inl rfl)
  change Factors (Good b) (2^1*61561)
  refine factor (P:=Good b) (e:=1) (w:=61561) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (61561^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_61561 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_61561 (by omega)
  exact one _

private theorem good_130321 {b : ℕ} (hb : 19≤b) : Good b 130321 := by
  change Good b (19^4)
  apply checkNode prime_19 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*65161)
  refine factor (P:=Good b) (e:=1) (w:=65161) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (17^1*3833)
  refine factor (P:=Good b) (e:=1) (w:=3833) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  change Factors (Good b) (3833^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_3833 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3833 (by omega)
  exact one _

private theorem good_137089 {b : ℕ} (_hb : 0≤b) : Good b 137089 := by
  change Good b (137089^1)
  apply checkNode prime_137089 (Or.inl rfl)
  change Factors (Good b) (2^1*68545)
  refine factor (P:=Good b) (e:=1) (w:=68545) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*13709)
  refine factor (P:=Good b) (e:=1) (w:=13709) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (13709^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_13709 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13709 (by omega)
  exact one _

private theorem good_139537 {b : ℕ} (hb : 3≤b) : Good b 139537 := by
  change Good b (139537^1)
  apply checkNode prime_139537 (Or.inl rfl)
  change Factors (Good b) (2^1*69769)
  refine factor (P:=Good b) (e:=1) (w:=69769) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*9967)
  refine factor (P:=Good b) (e:=1) (w:=9967) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (9967^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_9967 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9967 (by omega)
  exact one _

private theorem good_139921 {b : ℕ} (_hb : 0≤b) : Good b 139921 := by
  change Good b (139921^1)
  apply checkNode prime_139921 (Or.inl rfl)
  change Factors (Good b) (2^1*69961)
  refine factor (P:=Good b) (e:=1) (w:=69961) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (43^1*1627)
  refine factor (P:=Good b) (e:=1) (w:=1627) prime_43 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43 (by omega)
  change Factors (Good b) (1627^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1627 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1627 (by omega)
  exact one _

private theorem good_161051 {b : ℕ} (hb : 11≤b) : Good b 161051 := by
  change Good b (11^5)
  apply checkNode prime_11 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^2*40263)
  refine factor (P:=Good b) (e:=2) (w:=40263) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*13421)
  refine factor (P:=Good b) (e:=1) (w:=13421) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (13421^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_13421 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13421 (by omega)
  exact one _

private theorem good_169553 {b : ℕ} (_hb : 0≤b) : Good b 169553 := by
  change Good b (169553^1)
  apply checkNode prime_169553 (Or.inl rfl)
  change Factors (Good b) (2^1*84777)
  refine factor (P:=Good b) (e:=1) (w:=84777) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*28259)
  refine factor (P:=Good b) (e:=1) (w:=28259) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (7^1*4037)
  refine factor (P:=Good b) (e:=1) (w:=4037) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (11^1*367)
  refine factor (P:=Good b) (e:=1) (w:=367) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (367^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_367 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_367 (by omega)
  exact one _

private theorem good_174763 {b : ℕ} (_hb : 0≤b) : Good b 174763 := by
  change Good b (174763^1)
  apply checkNode prime_174763 (Or.inl rfl)
  change Factors (Good b) (2^2*43691)
  refine factor (P:=Good b) (e:=2) (w:=43691) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (43691^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_43691 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43691 (by omega)
  exact one _

private theorem good_246241 {b : ℕ} (_hb : 0≤b) : Good b 246241 := by
  change Good b (246241^1)
  apply checkNode prime_246241 (Or.inl rfl)
  change Factors (Good b) (2^1*123121)
  refine factor (P:=Good b) (e:=1) (w:=123121) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (123121^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_123121 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_123121 (by omega)
  exact one _

private theorem good_252283 {b : ℕ} (hb : 3≤b) : Good b 252283 := by
  change Good b (252283^1)
  apply checkNode prime_252283 (Or.inl rfl)
  change Factors (Good b) (2^2*63071)
  refine factor (P:=Good b) (e:=2) (w:=63071) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (59^1*1069)
  refine factor (P:=Good b) (e:=1) (w:=1069) prime_59 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_59 (by omega)
  change Factors (Good b) (1069^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1069 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1069 (by omega)
  exact one _

private theorem good_262657 {b : ℕ} (hb : 5≤b) : Good b 262657 := by
  change Good b (262657^1)
  apply checkNode prime_262657 (Or.inl rfl)
  change Factors (Good b) (2^1*131329)
  refine factor (P:=Good b) (e:=1) (w:=131329) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (11^1*11939)
  refine factor (P:=Good b) (e:=1) (w:=11939) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (11939^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_11939 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11939 (by omega)
  exact one _

private theorem good_268501 {b : ℕ} (hb : 5≤b) : Good b 268501 := by
  change Good b (268501^1)
  apply checkNode prime_268501 (Or.inl rfl)
  change Factors (Good b) (2^1*134251)
  refine factor (P:=Good b) (e:=1) (w:=134251) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (13^1*10327)
  refine factor (P:=Good b) (e:=1) (w:=10327) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (23^1*449)
  refine factor (P:=Good b) (e:=1) (w:=449) prime_23 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_23 (by omega)
  change Factors (Good b) (449^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_449 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_449 (by omega)
  exact one _

private theorem good_274177 {b : ℕ} (_hb : 0≤b) : Good b 274177 := by
  change Good b (274177^1)
  apply checkNode prime_274177 (Or.inl rfl)
  change Factors (Good b) (2^1*137089)
  refine factor (P:=Good b) (e:=1) (w:=137089) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (137089^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_137089 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_137089 (by omega)
  exact one _

private theorem good_279073 {b : ℕ} (hb : 3≤b) : Good b 279073 := by
  change Good b (279073^1)
  apply checkNode prime_279073 (Or.inl rfl)
  change Factors (Good b) (2^1*139537)
  refine factor (P:=Good b) (e:=1) (w:=139537) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (139537^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_139537 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_139537 (by omega)
  exact one _

private theorem good_279841 {b : ℕ} (hb : 23≤b) : Good b 279841 := by
  change Good b (23^4)
  apply checkNode prime_23 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*139921)
  refine factor (P:=Good b) (e:=1) (w:=139921) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (139921^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_139921 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_139921 (by omega)
  exact one _

private theorem good_335021 {b : ℕ} (hb : 5≤b) : Good b 335021 := by
  change Good b (335021^1)
  apply checkNode prime_335021 (Or.inl rfl)
  change Factors (Good b) (2^1*167511)
  refine factor (P:=Good b) (e:=1) (w:=167511) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*55837)
  refine factor (P:=Good b) (e:=1) (w:=55837) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (55837^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_55837 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_55837 (by omega)
  exact one _

private theorem good_353641 {b : ℕ} (hb : 7≤b) : Good b 353641 := by
  change Good b (353641^1)
  apply checkNode prime_353641 (Or.inl rfl)
  change Factors (Good b) (2^1*176821)
  refine factor (P:=Good b) (e:=1) (w:=176821) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (151^1*1171)
  refine factor (P:=Good b) (e:=1) (w:=1171) prime_151 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_151 (by omega)
  change Factors (Good b) (1171^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1171 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1171 (by omega)
  exact one _

private theorem good_371293 {b : ℕ} (hb : 13≤b) : Good b 371293 := by
  change Good b (13^5)
  apply checkNode prime_13 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*185647)
  refine factor (P:=Good b) (e:=1) (w:=185647) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*26521)
  refine factor (P:=Good b) (e:=1) (w:=26521) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (11^1*2411)
  refine factor (P:=Good b) (e:=1) (w:=2411) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (2411^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_2411 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2411 (by omega)
  exact one _

private theorem good_384773 {b : ℕ} (_hb : 0≤b) : Good b 384773 := by
  change Good b (384773^1)
  apply checkNode prime_384773 (Or.inl rfl)
  change Factors (Good b) (2^1*192387)
  refine factor (P:=Good b) (e:=1) (w:=192387) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*64129)
  refine factor (P:=Good b) (e:=1) (w:=64129) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (13^1*4933)
  refine factor (P:=Good b) (e:=1) (w:=4933) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (4933^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_4933 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_4933 (by omega)
  exact one _

private theorem good_390625 {b : ℕ} (hb : 5≤b) : Good b 390625 := by
  change Good b (5^8)
  apply checkNode prime_5 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*195313)
  refine factor (P:=Good b) (e:=1) (w:=195313) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (17^1*11489)
  refine factor (P:=Good b) (e:=1) (w:=11489) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  change Factors (Good b) (11489^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_11489 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11489 (by omega)
  exact one _

private theorem good_525313 {b : ℕ} (hb : 5≤b) : Good b 525313 := by
  change Good b (525313^1)
  apply checkNode prime_525313 (Or.inl rfl)
  change Factors (Good b) (2^1*262657)
  refine factor (P:=Good b) (e:=1) (w:=262657) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (262657^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_262657 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_262657 (by omega)
  exact one _

private theorem good_664669 {b : ℕ} (_hb : 0≤b) : Good b 664669 := by
  change Good b (664669^1)
  apply checkNode prime_664669 (Or.inl rfl)
  change Factors (Good b) (2^1*332335)
  refine factor (P:=Good b) (e:=1) (w:=332335) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*66467)
  refine factor (P:=Good b) (e:=1) (w:=66467) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (66467^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_66467 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_66467 (by omega)
  exact one _

private theorem good_707281 {b : ℕ} (hb : 29≤b) : Good b 707281 := by
  change Good b (29^4)
  apply checkNode prime_29 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*353641)
  refine factor (P:=Good b) (e:=1) (w:=353641) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (353641^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_353641 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_353641 (by omega)
  exact one _

private theorem good_823543 {b : ℕ} (hb : 7≤b) : Good b 823543 := by
  change Good b (7^7)
  apply checkNode prime_7 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^3*102943)
  refine factor (P:=Good b) (e:=3) (w:=102943) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (113^1*911)
  refine factor (P:=Good b) (e:=1) (w:=911) prime_113 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_113 (by omega)
  change Factors (Good b) (911^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_911 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_911 (by omega)
  exact one _

private theorem good_858001 {b : ℕ} (hb : 13≤b) : Good b 858001 := by
  change Good b (858001^1)
  apply checkNode prime_858001 (Or.inl rfl)
  change Factors (Good b) (2^1*429001)
  refine factor (P:=Good b) (e:=1) (w:=429001) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (19^1*22579)
  refine factor (P:=Good b) (e:=1) (w:=22579) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  change Factors (Good b) (67^1*337)
  refine factor (P:=Good b) (e:=1) (w:=337) prime_67 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_67 (by omega)
  change Factors (Good b) (337^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_337 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_337 (by omega)
  exact one _

private theorem good_920753 {b : ℕ} (hb : 17≤b) : Good b 920753 := by
  change Good b (920753^1)
  apply checkNode prime_920753 (Or.inl rfl)
  change Factors (Good b) (2^1*460377)
  refine factor (P:=Good b) (e:=1) (w:=460377) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^3*17051)
  refine factor (P:=Good b) (e:=3) (w:=17051) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_27 (by omega)
  change Factors (Good b) (17^2*59)
  refine factor (P:=Good b) (e:=2) (w:=59) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_289 (by omega)
  change Factors (Good b) (59^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_59 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_59 (by omega)
  exact one _

private theorem good_923521 {b : ℕ} (hb : 31≤b) : Good b 923521 := by
  change Good b (31^4)
  apply checkNode prime_31 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*461761)
  refine factor (P:=Good b) (e:=1) (w:=461761) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (409^1*1129)
  refine factor (P:=Good b) (e:=1) (w:=1129) prime_409 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_409 (by omega)
  change Factors (Good b) (1129^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1129 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1129 (by omega)
  exact one _

private theorem good_1329337 {b : ℕ} (_hb : 0≤b) : Good b 1329337 := by
  change Good b (1329337^1)
  apply checkNode prime_1329337 (Or.inl rfl)
  change Factors (Good b) (2^1*664669)
  refine factor (P:=Good b) (e:=1) (w:=664669) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (664669^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_664669 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_664669 (by omega)
  exact one _

private theorem good_1419857 {b : ℕ} (hb : 17≤b) : Good b 1419857 := by
  change Good b (17^5)
  apply checkNode prime_17 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*709929)
  refine factor (P:=Good b) (e:=1) (w:=709929) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*78881)
  refine factor (P:=Good b) (e:=2) (w:=78881) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (11^1*7171)
  refine factor (P:=Good b) (e:=1) (w:=7171) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (71^1*101)
  refine factor (P:=Good b) (e:=1) (w:=101) prime_71 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_71 (by omega)
  change Factors (Good b) (101^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_101 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_101 (by omega)
  exact one _

private theorem good_1623931 {b : ℕ} (hb : 3≤b) : Good b 1623931 := by
  change Good b (1623931^1)
  apply checkNode prime_1623931 (Or.inl rfl)
  change Factors (Good b) (2^2*405983)
  refine factor (P:=Good b) (e:=2) (w:=405983) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (181^1*2243)
  refine factor (P:=Good b) (e:=1) (w:=2243) prime_181 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_181 (by omega)
  change Factors (Good b) (2243^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_2243 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2243 (by omega)
  exact one _

private theorem good_1771561 {b : ℕ} (hb : 11≤b) : Good b 1771561 := by
  change Good b (11^6)
  apply checkNode prime_11 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*885781)
  refine factor (P:=Good b) (e:=1) (w:=885781) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (13^1*68137)
  refine factor (P:=Good b) (e:=1) (w:=68137) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (61^1*1117)
  refine factor (P:=Good b) (e:=1) (w:=1117) prime_61 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_61 (by omega)
  change Factors (Good b) (1117^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1117 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1117 (by omega)
  exact one _

private theorem good_1863581 {b : ℕ} (hb : 43≤b) : Good b 1863581 := by
  change Good b (1863581^1)
  apply checkNode prime_1863581 (Or.inl rfl)
  change Factors (Good b) (2^1*931791)
  refine factor (P:=Good b) (e:=1) (w:=931791) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*310597)
  refine factor (P:=Good b) (e:=1) (w:=310597) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (7^1*44371)
  refine factor (P:=Good b) (e:=1) (w:=44371) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (44371^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_44371 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_44371 (by omega)
  exact one _

private theorem good_1908451 {b : ℕ} (hb : 7≤b) : Good b 1908451 := by
  change Good b (1908451^1)
  apply checkNode prime_1908451 (Or.inl rfl)
  change Factors (Good b) (2^2*477113)
  refine factor (P:=Good b) (e:=2) (w:=477113) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^3*1391)
  refine factor (P:=Good b) (e:=3) (w:=1391) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_343 (by omega)
  change Factors (Good b) (13^1*107)
  refine factor (P:=Good b) (e:=1) (w:=107) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (107^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_107 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_107 (by omega)
  exact one _

private theorem good_1953125 {b : ℕ} (hb : 5≤b) : Good b 1953125 := by
  change Good b (5^9)
  apply checkNode prime_5 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*976563)
  refine factor (P:=Good b) (e:=1) (w:=976563) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^3*36169)
  refine factor (P:=Good b) (e:=3) (w:=36169) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_27 (by omega)
  change Factors (Good b) (7^1*5167)
  refine factor (P:=Good b) (e:=1) (w:=5167) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (5167^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_5167 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5167 (by omega)
  exact one _

private theorem good_2476099 {b : ℕ} (hb : 19≤b) : Good b 2476099 := by
  change Good b (19^5)
  apply checkNode prime_19 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^2*619025)
  refine factor (P:=Good b) (e:=2) (w:=619025) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^2*24761)
  refine factor (P:=Good b) (e:=2) (w:=24761) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_25 (by omega)
  change Factors (Good b) (11^1*2251)
  refine factor (P:=Good b) (e:=1) (w:=2251) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (2251^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_2251 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2251 (by omega)
  exact one _

private theorem good_2796203 {b : ℕ} (hb : 3≤b) : Good b 2796203 := by
  change Good b (2796203^1)
  apply checkNode prime_2796203 (Or.inl rfl)
  change Factors (Good b) (2^2*699051)
  refine factor (P:=Good b) (e:=2) (w:=699051) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*233017)
  refine factor (P:=Good b) (e:=1) (w:=233017) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (43^1*5419)
  refine factor (P:=Good b) (e:=1) (w:=5419) prime_43 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43 (by omega)
  change Factors (Good b) (5419^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_5419 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5419 (by omega)
  exact one _

private theorem good_3033169 {b : ℕ} (_hb : 0≤b) : Good b 3033169 := by
  change Good b (3033169^1)
  apply checkNode prime_3033169 (Or.inl rfl)
  change Factors (Good b) (2^1*1516585)
  refine factor (P:=Good b) (e:=1) (w:=1516585) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*303317)
  refine factor (P:=Good b) (e:=1) (w:=303317) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (7^1*43331)
  refine factor (P:=Good b) (e:=1) (w:=43331) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (43331^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_43331 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43331 (by omega)
  exact one _

private theorem good_3350209 {b : ℕ} (hb : 5≤b) : Good b 3350209 := by
  change Good b (3350209^1)
  apply checkNode prime_3350209 (Or.inl rfl)
  change Factors (Good b) (2^1*1675105)
  refine factor (P:=Good b) (e:=1) (w:=1675105) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*335021)
  refine factor (P:=Good b) (e:=1) (w:=335021) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (335021^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_335021 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_335021 (by omega)
  exact one _

private theorem good_4826809 {b : ℕ} (hb : 13≤b) : Good b 4826809 := by
  change Good b (13^6)
  apply checkNode prime_13 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*2413405)
  refine factor (P:=Good b) (e:=1) (w:=2413405) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*482681)
  refine factor (P:=Good b) (e:=1) (w:=482681) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (17^1*28393)
  refine factor (P:=Good b) (e:=1) (w:=28393) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  change Factors (Good b) (28393^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_28393 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_28393 (by omega)
  exact one _

private theorem good_5764801 {b : ℕ} (hb : 7≤b) : Good b 5764801 := by
  change Good b (7^8)
  apply checkNode prime_7 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*2882401)
  refine factor (P:=Good b) (e:=1) (w:=2882401) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (17^1*169553)
  refine factor (P:=Good b) (e:=1) (w:=169553) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  change Factors (Good b) (169553^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_169553 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_169553 (by omega)
  exact one _

private theorem good_6436343 {b : ℕ} (hb : 23≤b) : Good b 6436343 := by
  change Good b (23^5)
  apply checkNode prime_23 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^3*804543)
  refine factor (P:=Good b) (e:=3) (w:=804543) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*268181)
  refine factor (P:=Good b) (e:=1) (w:=268181) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (31^1*8651)
  refine factor (P:=Good b) (e:=1) (w:=8651) prime_31 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_31 (by omega)
  change Factors (Good b) (41^1*211)
  refine factor (P:=Good b) (e:=1) (w:=211) prime_41 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_41 (by omega)
  change Factors (Good b) (211^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_211 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_211 (by omega)
  exact one _

private theorem good_6700417 {b : ℕ} (hb : 5≤b) : Good b 6700417 := by
  change Good b (6700417^1)
  apply checkNode prime_6700417 (Or.inl rfl)
  change Factors (Good b) (2^1*3350209)
  refine factor (P:=Good b) (e:=1) (w:=3350209) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3350209^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_3350209 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3350209 (by omega)
  exact one _

private theorem good_9765625 {b : ℕ} (hb : 5≤b) : Good b 9765625 := by
  change Good b (5^10)
  apply checkNode prime_5 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*4882813)
  refine factor (P:=Good b) (e:=1) (w:=4882813) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (13^1*375601)
  refine factor (P:=Good b) (e:=1) (w:=375601) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (41^1*9161)
  refine factor (P:=Good b) (e:=1) (w:=9161) prime_41 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_41 (by omega)
  change Factors (Good b) (9161^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_9161 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9161 (by omega)
  exact one _

private theorem good_10589741 {b : ℕ} (hb : 3≤b) : Good b 10589741 := by
  change Good b (10589741^1)
  apply checkNode prime_10589741 (Or.inl rfl)
  change Factors (Good b) (2^1*5294871)
  refine factor (P:=Good b) (e:=1) (w:=5294871) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*588319)
  refine factor (P:=Good b) (e:=2) (w:=588319) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (17^1*34607)
  refine factor (P:=Good b) (e:=1) (w:=34607) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  change Factors (Good b) (34607^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_34607 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_34607 (by omega)
  exact one _

private theorem good_15790321 {b : ℕ} (hb : 11≤b) : Good b 15790321 := by
  change Good b (15790321^1)
  apply checkNode prime_15790321 (Or.inl rfl)
  change Factors (Good b) (2^1*7895161)
  refine factor (P:=Good b) (e:=1) (w:=7895161) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (1361^1*5801)
  refine factor (P:=Good b) (e:=1) (w:=5801) prime_1361 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1361 (by omega)
  change Factors (Good b) (5801^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_5801 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5801 (by omega)
  exact one _

private theorem good_18837001 {b : ℕ} (hb : 11≤b) : Good b 18837001 := by
  change Good b (18837001^1)
  apply checkNode prime_18837001 (Or.inl rfl)
  change Factors (Good b) (2^1*9418501)
  refine factor (P:=Good b) (e:=1) (w:=9418501) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (139^1*67759)
  refine factor (P:=Good b) (e:=1) (w:=67759) prime_139 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_139 (by omega)
  change Factors (Good b) (67759^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_67759 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_67759 (by omega)
  exact one _

private theorem good_19487171 {b : ℕ} (hb : 11≤b) : Good b 19487171 := by
  change Good b (11^7)
  apply checkNode prime_11 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^2*4871793)
  refine factor (P:=Good b) (e:=2) (w:=4871793) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*1623931)
  refine factor (P:=Good b) (e:=1) (w:=1623931) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (1623931^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1623931 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1623931 (by omega)
  exact one _

private theorem good_20511149 {b : ℕ} (hb : 29≤b) : Good b 20511149 := by
  change Good b (29^5)
  apply checkNode prime_29 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*10255575)
  refine factor (P:=Good b) (e:=1) (w:=10255575) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*3418525)
  refine factor (P:=Good b) (e:=1) (w:=3418525) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (5^2*136741)
  refine factor (P:=Good b) (e:=2) (w:=136741) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_25 (by omega)
  change Factors (Good b) (11^1*12431)
  refine factor (P:=Good b) (e:=1) (w:=12431) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (31^1*401)
  refine factor (P:=Good b) (e:=1) (w:=401) prime_31 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_31 (by omega)
  change Factors (Good b) (401^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_401 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_401 (by omega)
  exact one _

private theorem good_22253377 {b : ℕ} (hb : 3≤b) : Good b 22253377 := by
  change Good b (22253377^1)
  apply checkNode prime_22253377 (Or.inl rfl)
  change Factors (Good b) (2^1*11126689)
  refine factor (P:=Good b) (e:=1) (w:=11126689) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*1589527)
  refine factor (P:=Good b) (e:=1) (w:=1589527) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (971^1*1637)
  refine factor (P:=Good b) (e:=1) (w:=1637) prime_971 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_971 (by omega)
  change Factors (Good b) (1637^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1637 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1637 (by omega)
  exact one _

private theorem good_22366891 {b : ℕ} (hb : 3≤b) : Good b 22366891 := by
  change Good b (22366891^1)
  apply checkNode prime_22366891 (Or.inl rfl)
  change Factors (Good b) (2^2*5591723)
  refine factor (P:=Good b) (e:=2) (w:=5591723) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (557^1*10039)
  refine factor (P:=Good b) (e:=1) (w:=10039) prime_557 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_557 (by omega)
  change Factors (Good b) (10039^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_10039 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_10039 (by omega)
  exact one _

private theorem good_22623917 {b : ℕ} (hb : 3≤b) : Good b 22623917 := by
  change Good b (22623917^1)
  apply checkNode prime_22623917 (Or.inl rfl)
  change Factors (Good b) (2^1*11311959)
  refine factor (P:=Good b) (e:=1) (w:=11311959) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*3770653)
  refine factor (P:=Good b) (e:=1) (w:=3770653) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (139^1*27127)
  refine factor (P:=Good b) (e:=1) (w:=27127) prime_139 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_139 (by omega)
  change Factors (Good b) (27127^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_27127 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_27127 (by omega)
  exact one _

private theorem good_24137569 {b : ℕ} (hb : 17≤b) : Good b 24137569 := by
  change Good b (17^6)
  apply checkNode prime_17 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*12068785)
  refine factor (P:=Good b) (e:=1) (w:=12068785) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*2413757)
  refine factor (P:=Good b) (e:=1) (w:=2413757) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (29^1*83233)
  refine factor (P:=Good b) (e:=1) (w:=83233) prime_29 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_29 (by omega)
  change Factors (Good b) (83233^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_83233 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_83233 (by omega)
  exact one _

private theorem good_25781083 {b : ℕ} (hb : 17≤b) : Good b 25781083 := by
  change Good b (25781083^1)
  apply checkNode prime_25781083 (Or.inl rfl)
  change Factors (Good b) (2^2*6445271)
  refine factor (P:=Good b) (e:=2) (w:=6445271) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^1*920753)
  refine factor (P:=Good b) (e:=1) (w:=920753) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (920753^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_920753 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_920753 (by omega)
  exact one _

private theorem good_28629151 {b : ℕ} (hb : 31≤b) : Good b 28629151 := by
  change Good b (31^5)
  apply checkNode prime_31 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^5*894661)
  refine factor (P:=Good b) (e:=5) (w:=894661) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (41^1*21821)
  refine factor (P:=Good b) (e:=1) (w:=21821) prime_41 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_41 (by omega)
  change Factors (Good b) (21821^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_21821 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_21821 (by omega)
  exact one _

private theorem good_40353607 {b : ℕ} (hb : 7≤b) : Good b 40353607 := by
  change Good b (7^9)
  apply checkNode prime_7 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^3*5044201)
  refine factor (P:=Good b) (e:=3) (w:=5044201) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (43^1*117307)
  refine factor (P:=Good b) (e:=1) (w:=117307) prime_43 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43 (by omega)
  change Factors (Good b) (117307^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_117307 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_117307 (by omega)
  exact one _

private theorem good_47045881 {b : ℕ} (hb : 19≤b) : Good b 47045881 := by
  change Good b (19^6)
  apply checkNode prime_19 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*23522941)
  refine factor (P:=Good b) (e:=1) (w:=23522941) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (13^2*139189)
  refine factor (P:=Good b) (e:=2) (w:=139189) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_169 (by omega)
  change Factors (Good b) (181^1*769)
  refine factor (P:=Good b) (e:=1) (w:=769) prime_181 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_181 (by omega)
  change Factors (Good b) (769^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_769 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_769 (by omega)
  exact one _

private theorem good_48828125 {b : ℕ} (hb : 5≤b) : Good b 48828125 := by
  change Good b (5^11)
  apply checkNode prime_5 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*24414063)
  refine factor (P:=Good b) (e:=1) (w:=24414063) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*8138021)
  refine factor (P:=Good b) (e:=1) (w:=8138021) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (23^1*353827)
  refine factor (P:=Good b) (e:=1) (w:=353827) prime_23 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_23 (by omega)
  change Factors (Good b) (67^1*5281)
  refine factor (P:=Good b) (e:=1) (w:=5281) prime_67 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_67 (by omega)
  change Factors (Good b) (5281^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_5281 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5281 (by omega)
  exact one _

private theorem good_48912491 {b : ℕ} (hb : 5≤b) : Good b 48912491 := by
  change Good b (48912491^1)
  apply checkNode prime_48912491 (Or.inl rfl)
  change Factors (Good b) (2^2*12228123)
  refine factor (P:=Good b) (e:=2) (w:=12228123) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*4076041)
  refine factor (P:=Good b) (e:=1) (w:=4076041) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (709^1*5749)
  refine factor (P:=Good b) (e:=1) (w:=5749) prime_709 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_709 (by omega)
  change Factors (Good b) (5749^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_5749 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5749 (by omega)
  exact one _

private theorem good_62748517 {b : ℕ} (hb : 13≤b) : Good b 62748517 := by
  change Good b (13^7)
  apply checkNode prime_13 (Or.inr (Or.inl (by omega)))
  change Factors (Good b) (2^1*31374259)
  refine factor (P:=Good b) (e:=1) (w:=31374259) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (7^2*640291)
  refine factor (P:=Good b) (e:=2) (w:=640291) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_49 (by omega)
  change Factors (Good b) (29^1*22079)
  refine factor (P:=Good b) (e:=1) (w:=22079) prime_29 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_29 (by omega)
  change Factors (Good b) (22079^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_22079 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_22079 (by omega)
  exact one _

private theorem good_107367629 {b : ℕ} (hb : 3≤b) : Good b 107367629 := by
  change Good b (107367629^1)
  apply checkNode prime_107367629 (Or.inl rfl)
  change Factors (Good b) (2^1*53683815)
  refine factor (P:=Good b) (e:=1) (w:=53683815) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*17894605)
  refine factor (P:=Good b) (e:=1) (w:=17894605) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (5^1*3578921)
  refine factor (P:=Good b) (e:=1) (w:=3578921) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (421^1*8501)
  refine factor (P:=Good b) (e:=1) (w:=8501) prime_421 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_421 (by omega)
  change Factors (Good b) (8501^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_8501 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_8501 (by omega)
  exact one _

private theorem good_160465489 {b : ℕ} (hb : 3≤b) : Good b 160465489 := by
  change Good b (160465489^1)
  apply checkNode prime_160465489 (Or.inl rfl)
  change Factors (Good b) (2^1*80232745)
  refine factor (P:=Good b) (e:=1) (w:=80232745) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*16046549)
  refine factor (P:=Good b) (e:=1) (w:=16046549) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (331^1*48479)
  refine factor (P:=Good b) (e:=1) (w:=48479) prime_331 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_331 (by omega)
  change Factors (Good b) (48479^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_48479 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_48479 (by omega)
  exact one _

private theorem good_207376571 {b : ℕ} (_hb : 0≤b) : Good b 207376571 := by
  change Good b (207376571^1)
  apply checkNode prime_207376571 (Or.inl rfl)
  change Factors (Good b) (2^2*51844143)
  refine factor (P:=Good b) (e:=2) (w:=51844143) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*17281381)
  refine factor (P:=Good b) (e:=1) (w:=17281381) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (13^1*1329337)
  refine factor (P:=Good b) (e:=1) (w:=1329337) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (1329337^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1329337 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1329337 (by omega)
  exact one _

private theorem good_308761441 {b : ℕ} (_hb : 0≤b) : Good b 308761441 := by
  change Good b (308761441^1)
  apply checkNode prime_308761441 (Or.inl rfl)
  change Factors (Good b) (2^1*154380721)
  refine factor (P:=Good b) (e:=1) (w:=154380721) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (11^1*14034611)
  refine factor (P:=Good b) (e:=1) (w:=14034611) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (3583^1*3917)
  refine factor (P:=Good b) (e:=1) (w:=3917) prime_3583 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3583 (by omega)
  change Factors (Good b) (3917^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_3917 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3917 (by omega)
  exact one _

private theorem good_536903681 {b : ℕ} (hb : 13≤b) : Good b 536903681 := by
  change Good b (536903681^1)
  apply checkNode prime_536903681 (Or.inl rfl)
  change Factors (Good b) (2^1*268451841)
  refine factor (P:=Good b) (e:=1) (w:=268451841) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*89483947)
  refine factor (P:=Good b) (e:=1) (w:=89483947) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (7^2*1826203)
  refine factor (P:=Good b) (e:=2) (w:=1826203) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_49 (by omega)
  change Factors (Good b) (337^1*5419)
  refine factor (P:=Good b) (e:=1) (w:=5419) prime_337 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_337 (by omega)
  change Factors (Good b) (5419^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_5419 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5419 (by omega)
  exact one _

private theorem good_715827883 {b : ℕ} (_hb : 0≤b) : Good b 715827883 := by
  change Good b (715827883^1)
  apply checkNode prime_715827883 (Or.inl rfl)
  change Factors (Good b) (2^2*178956971)
  refine factor (P:=Good b) (e:=2) (w:=178956971) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (59^1*3033169)
  refine factor (P:=Good b) (e:=1) (w:=3033169) prime_59 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_59 (by omega)
  change Factors (Good b) (3033169^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_3033169 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3033169 (by omega)
  exact one _

private theorem good_1221691517 {b : ℕ} (hb : 3≤b) : Good b 1221691517 := by
  change Good b (1221691517^1)
  apply checkNode prime_1221691517 (Or.inl rfl)
  change Factors (Good b) (2^1*610845759)
  refine factor (P:=Good b) (e:=1) (w:=610845759) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^3*22623917)
  refine factor (P:=Good b) (e:=3) (w:=22623917) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_27 (by omega)
  change Factors (Good b) (22623917^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_22623917 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_22623917 (by omega)
  exact one _

private theorem good_1824726041 {b : ℕ} (hb : 3≤b) : Good b 1824726041 := by
  change Good b (1824726041^1)
  apply checkNode prime_1824726041 (Or.inl rfl)
  change Factors (Good b) (2^1*912363021)
  refine factor (P:=Good b) (e:=1) (w:=912363021) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^4*11263741)
  refine factor (P:=Good b) (e:=4) (w:=11263741) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_81 (by omega)
  change Factors (Good b) (17^1*662573)
  refine factor (P:=Good b) (e:=1) (w:=662573) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  change Factors (Good b) (79^1*8387)
  refine factor (P:=Good b) (e:=1) (w:=8387) prime_79 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_79 (by omega)
  change Factors (Good b) (8387^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_8387 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_8387 (by omega)
  exact one _

private theorem good_2139127681 {b : ℕ} (hb : 3≤b) : Good b 2139127681 := by
  change Good b (2139127681^1)
  apply checkNode prime_2139127681 (Or.inl rfl)
  change Factors (Good b) (2^1*1069563841)
  refine factor (P:=Good b) (e:=1) (w:=1069563841) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (101^1*10589741)
  refine factor (P:=Good b) (e:=1) (w:=10589741) prime_101 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_101 (by omega)
  change Factors (Good b) (10589741^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_10589741 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_10589741 (by omega)
  exact one _

private theorem good_2931542417 {b : ℕ} (hb : 3≤b) : Good b 2931542417 := by
  change Good b (2931542417^1)
  apply checkNode prime_2931542417 (Or.inl rfl)
  change Factors (Good b) (2^1*1465771209)
  refine factor (P:=Good b) (e:=1) (w:=1465771209) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*488590403)
  refine factor (P:=Good b) (e:=1) (w:=488590403) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (7^1*69798629)
  refine factor (P:=Good b) (e:=1) (w:=69798629) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_7 (by omega)
  change Factors (Good b) (23^1*3034723)
  refine factor (P:=Good b) (e:=1) (w:=3034723) prime_23 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_23 (by omega)
  change Factors (Good b) (367^1*8269)
  refine factor (P:=Good b) (e:=1) (w:=8269) prime_367 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_367 (by omega)
  change Factors (Good b) (8269^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_8269 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_8269 (by omega)
  exact one _

private theorem good_4278255361 {b : ℕ} (hb : 3≤b) : Good b 4278255361 := by
  change Good b (4278255361^1)
  apply checkNode prime_4278255361 (Or.inl rfl)
  change Factors (Good b) (2^1*2139127681)
  refine factor (P:=Good b) (e:=1) (w:=2139127681) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (2139127681^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_2139127681 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2139127681 (by omega)
  exact one _

private theorem good_4562284561 {b : ℕ} (_hb : 0≤b) : Good b 4562284561 := by
  change Good b (4562284561^1)
  apply checkNode prime_4562284561 (Or.inl rfl)
  change Factors (Good b) (2^1*2281142281)
  refine factor (P:=Good b) (e:=1) (w:=2281142281) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (11^1*207376571)
  refine factor (P:=Good b) (e:=1) (w:=207376571) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (207376571^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_207376571 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_207376571 (by omega)
  exact one _

private theorem good_8831418697 {b : ℕ} (hb : 3≤b) : Good b 8831418697 := by
  change Good b (8831418697^1)
  apply checkNode prime_8831418697 (Or.inl rfl)
  change Factors (Good b) (2^1*4415709349)
  refine factor (P:=Good b) (e:=1) (w:=4415709349) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (23^1*191987363)
  refine factor (P:=Good b) (e:=1) (w:=191987363) prime_23 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_23 (by omega)
  change Factors (Good b) (761^1*252283)
  refine factor (P:=Good b) (e:=1) (w:=252283) prime_761 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_761 (by omega)
  change Factors (Good b) (252283^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_252283 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_252283 (by omega)
  exact one _

private theorem good_9068495483 {b : ℕ} (hb : 5≤b) : Good b 9068495483 := by
  change Good b (9068495483^1)
  apply checkNode prime_9068495483 (Or.inl rfl)
  change Factors (Good b) (2^2*2267123871)
  refine factor (P:=Good b) (e:=2) (w:=2267123871) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*755707957)
  refine factor (P:=Good b) (e:=1) (w:=755707957) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (19^1*39774103)
  refine factor (P:=Good b) (e:=1) (w:=39774103) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  change Factors (Good b) (101^1*393803)
  refine factor (P:=Good b) (e:=1) (w:=393803) prime_101 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_101 (by omega)
  change Factors (Good b) (197^1*1999)
  refine factor (P:=Good b) (e:=1) (w:=1999) prime_197 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_197 (by omega)
  change Factors (Good b) (1999^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1999 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1999 (by omega)
  exact one _

private theorem good_54410972897 {b : ℕ} (hb : 5≤b) : Good b 54410972897 := by
  change Good b (54410972897^1)
  apply checkNode prime_54410972897 (Or.inl rfl)
  change Factors (Good b) (2^1*27205486449)
  refine factor (P:=Good b) (e:=1) (w:=27205486449) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*9068495483)
  refine factor (P:=Good b) (e:=1) (w:=9068495483) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (9068495483^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_9068495483 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9068495483 (by omega)
  exact one _

private theorem good_77158673929 {b : ℕ} (hb : 7≤b) : Good b 77158673929 := by
  change Good b (77158673929^1)
  apply checkNode prime_77158673929 (Or.inl rfl)
  change Factors (Good b) (2^1*38579336965)
  refine factor (P:=Good b) (e:=1) (w:=38579336965) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (5^1*7715867393)
  refine factor (P:=Good b) (e:=1) (w:=7715867393) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (13^1*593528261)
  refine factor (P:=Good b) (e:=1) (w:=593528261) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (311^1*1908451)
  refine factor (P:=Good b) (e:=1) (w:=1908451) prime_311 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_311 (by omega)
  change Factors (Good b) (1908451^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1908451 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1908451 (by omega)
  exact one _

private theorem good_165768537521 {b : ℕ} (hb : 7≤b) : Good b 165768537521 := by
  change Good b (165768537521^1)
  apply checkNode prime_165768537521 (Or.inl rfl)
  change Factors (Good b) (2^1*82884268761)
  refine factor (P:=Good b) (e:=1) (w:=82884268761) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^1*27628089587)
  refine factor (P:=Good b) (e:=1) (w:=27628089587) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (7^2*563838563)
  refine factor (P:=Good b) (e:=2) (w:=563838563) prime_7 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_49 (by omega)
  change Factors (Good b) (79^1*7137197)
  refine factor (P:=Good b) (e:=1) (w:=7137197) prime_79 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_79 (by omega)
  change Factors (Good b) (499^1*14303)
  refine factor (P:=Good b) (e:=1) (w:=14303) prime_499 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_499 (by omega)
  change Factors (Good b) (14303^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_14303 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_14303 (by omega)
  exact one _

private theorem good_1275445943747 {b : ℕ} (hb : 3≤b) : Good b 1275445943747 := by
  change Good b (1275445943747^1)
  apply checkNode prime_1275445943747 (Or.inl rfl)
  change Factors (Good b) (2^2*318861485937)
  refine factor (P:=Good b) (e:=2) (w:=318861485937) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*35429053993)
  refine factor (P:=Good b) (e:=2) (w:=35429053993) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (29^1*1221691517)
  refine factor (P:=Good b) (e:=1) (w:=1221691517) prime_29 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_29 (by omega)
  change Factors (Good b) (1221691517^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1221691517 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1221691517 (by omega)
  exact one _

private theorem good_2932031007403 {b : ℕ} (hb : 3≤b) : Good b 2932031007403 := by
  change Good b (2932031007403^1)
  apply checkNode prime_2932031007403 (Or.inl rfl)
  change Factors (Good b) (2^2*733007751851)
  refine factor (P:=Good b) (e:=2) (w:=733007751851) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (83^1*8831418697)
  refine factor (P:=Good b) (e:=1) (w:=8831418697) prime_83 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_83 (by omega)
  change Factors (Good b) (8831418697^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_8831418697 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_8831418697 (by omega)
  exact one _

private theorem good_4363953127297 {b : ℕ} (hb : 19≤b) : Good b 4363953127297 := by
  change Good b (4363953127297^1)
  apply checkNode prime_4363953127297 (Or.inl rfl)
  change Factors (Good b) (2^1*2181976563649)
  refine factor (P:=Good b) (e:=1) (w:=2181976563649) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (19^2*6044256409)
  refine factor (P:=Good b) (e:=2) (w:=6044256409) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_361 (by omega)
  change Factors (Good b) (73^1*82798033)
  refine factor (P:=Good b) (e:=1) (w:=82798033) prime_73 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_73 (by omega)
  change Factors (Good b) (829^1*99877)
  refine factor (P:=Good b) (e:=1) (w:=99877) prime_829 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_829 (by omega)
  change Factors (Good b) (99877^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_99877 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_99877 (by omega)
  exact one _

private theorem good_28059810762433 {b : ℕ} (hb : 3≤b) : Good b 28059810762433 := by
  change Good b (28059810762433^1)
  apply checkNode prime_28059810762433 (Or.inl rfl)
  change Factors (Good b) (2^1*14029905381217)
  refine factor (P:=Good b) (e:=1) (w:=14029905381217) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (11^1*1275445943747)
  refine factor (P:=Good b) (e:=1) (w:=1275445943747) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (1275445943747^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1275445943747 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1275445943747 (by omega)
  exact one _

private theorem good_67280421310721 {b : ℕ} (hb : 43≤b) : Good b 67280421310721 := by
  change Good b (67280421310721^1)
  apply checkNode prime_67280421310721 (Or.inl rfl)
  change Factors (Good b) (2^1*33640210655361)
  refine factor (P:=Good b) (e:=1) (w:=33640210655361) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (3^2*3737801183929)
  refine factor (P:=Good b) (e:=2) (w:=3737801183929) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (109^1*34291753981)
  refine factor (P:=Good b) (e:=1) (w:=34291753981) prime_109 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_109 (by omega)
  change Factors (Good b) (18401^1*1863581)
  refine factor (P:=Good b) (e:=1) (w:=1863581) prime_18401 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_18401 (by omega)
  change Factors (Good b) (1863581^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1863581 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1863581 (by omega)
  exact one _

private theorem good_768614336404564651 {b : ℕ} (hb : 5≤b) : Good b 768614336404564651 := by
  change Good b (768614336404564651^1)
  apply checkNode prime_768614336404564651 (Or.inl rfl)
  change Factors (Good b) (2^2*192153584101141163)
  refine factor (P:=Good b) (e:=2) (w:=192153584101141163) prime_2 (by decide) (by decide) ?_ ?_
  · exact fun ne => (ne rfl).elim
  change Factors (Good b) (2833^1*67826891670011)
  refine factor (P:=Good b) (e:=1) (w:=67826891670011) prime_2833 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2833 (by omega)
  change Factors (Good b) (37171^1*1824726041)
  refine factor (P:=Good b) (e:=1) (w:=1824726041) prime_37171 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_37171 (by omega)
  change Factors (Good b) (1824726041^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1824726041 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1824726041 (by omega)
  exact one _

private theorem good_2 {b : ℕ} (_hb : 0≤b) : Good b 2 := by
  change Good b (2^1)
  apply checkNode prime_2 (Or.inl rfl)
  change Factors (Good b) (3^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  exact one _

private theorem good_4 {b : ℕ} (_hb : 0≤b) : Good b 4 := by
  change Good b (2^2)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (5^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  exact one _

private theorem good_8 {b : ℕ} (hb : 3≤b) : Good b 8 := by
  change Good b (2^3)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^2*1)
  refine factor (P:=Good b) (e:=2) (w:=1) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  exact one _

private theorem good_16 {b : ℕ} (hb : 3≤b) : Good b 16 := by
  change Good b (2^4)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (17^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  exact one _

private theorem good_32 {b : ℕ} (_hb : 0≤b) : Good b 32 := by
  change Good b (2^5)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*11)
  refine factor (P:=Good b) (e:=1) (w:=11) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (11^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  exact one _

private theorem good_64 {b : ℕ} (_hb : 0≤b) : Good b 64 := by
  change Good b (2^6)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (5^1*13)
  refine factor (P:=Good b) (e:=1) (w:=13) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (13^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  exact one _

private theorem good_128 {b : ℕ} (_hb : 0≤b) : Good b 128 := by
  change Good b (2^7)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*43)
  refine factor (P:=Good b) (e:=1) (w:=43) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (43^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_43 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43 (by omega)
  exact one _

private theorem good_256 {b : ℕ} (_hb : 0≤b) : Good b 256 := by
  change Good b (2^8)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (257^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_257 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_257 (by omega)
  exact one _

private theorem good_512 {b : ℕ} (hb : 3≤b) : Good b 512 := by
  change Good b (2^9)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^3*19)
  refine factor (P:=Good b) (e:=3) (w:=19) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_27 (by omega)
  change Factors (Good b) (19^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  exact one _

private theorem good_1024 {b : ℕ} (hb : 5≤b) : Good b 1024 := by
  change Good b (2^10)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (5^2*41)
  refine factor (P:=Good b) (e:=2) (w:=41) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_25 (by omega)
  change Factors (Good b) (41^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_41 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_41 (by omega)
  exact one _

private theorem good_2048 {b : ℕ} (hb : 3≤b) : Good b 2048 := by
  change Good b (2^11)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*683)
  refine factor (P:=Good b) (e:=1) (w:=683) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (683^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_683 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_683 (by omega)
  exact one _

private theorem good_4096 {b : ℕ} (hb : 11≤b) : Good b 4096 := by
  change Good b (2^12)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (17^1*241)
  refine factor (P:=Good b) (e:=1) (w:=241) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  change Factors (Good b) (241^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_241 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_241 (by omega)
  exact one _

private theorem good_8192 {b : ℕ} (hb : 3≤b) : Good b 8192 := by
  change Good b (2^13)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*2731)
  refine factor (P:=Good b) (e:=1) (w:=2731) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (2731^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_2731 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2731 (by omega)
  exact one _

private theorem good_16384 {b : ℕ} (_hb : 0≤b) : Good b 16384 := by
  change Good b (2^14)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (5^1*3277)
  refine factor (P:=Good b) (e:=1) (w:=3277) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (29^1*113)
  refine factor (P:=Good b) (e:=1) (w:=113) prime_29 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_29 (by omega)
  change Factors (Good b) (113^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_113 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_113 (by omega)
  exact one _

private theorem good_32768 {b : ℕ} (hb : 3≤b) : Good b 32768 := by
  change Good b (2^15)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^2*3641)
  refine factor (P:=Good b) (e:=2) (w:=3641) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (11^1*331)
  refine factor (P:=Good b) (e:=1) (w:=331) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (331^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_331 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_331 (by omega)
  exact one _

private theorem good_65536 {b : ℕ} (hb : 3≤b) : Good b 65536 := by
  change Good b (2^16)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (65537^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_65537 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_65537 (by omega)
  exact one _

private theorem good_131072 {b : ℕ} (_hb : 0≤b) : Good b 131072 := by
  change Good b (2^17)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*43691)
  refine factor (P:=Good b) (e:=1) (w:=43691) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (43691^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_43691 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43691 (by omega)
  exact one _

private theorem good_262144 {b : ℕ} (_hb : 0≤b) : Good b 262144 := by
  change Good b (2^18)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (5^1*52429)
  refine factor (P:=Good b) (e:=1) (w:=52429) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (13^1*4033)
  refine factor (P:=Good b) (e:=1) (w:=4033) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (37^1*109)
  refine factor (P:=Good b) (e:=1) (w:=109) prime_37 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_37 (by omega)
  change Factors (Good b) (109^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_109 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_109 (by omega)
  exact one _

private theorem good_524288 {b : ℕ} (_hb : 0≤b) : Good b 524288 := by
  change Good b (2^19)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*174763)
  refine factor (P:=Good b) (e:=1) (w:=174763) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (174763^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_174763 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_174763 (by omega)
  exact one _

private theorem good_1048576 {b : ℕ} (hb : 3≤b) : Good b 1048576 := by
  change Good b (2^20)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (17^1*61681)
  refine factor (P:=Good b) (e:=1) (w:=61681) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  change Factors (Good b) (61681^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_61681 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_61681 (by omega)
  exact one _

private theorem good_2097152 {b : ℕ} (hb : 3≤b) : Good b 2097152 := by
  change Good b (2^21)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^2*233017)
  refine factor (P:=Good b) (e:=2) (w:=233017) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (43^1*5419)
  refine factor (P:=Good b) (e:=1) (w:=5419) prime_43 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43 (by omega)
  change Factors (Good b) (5419^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_5419 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5419 (by omega)
  exact one _

private theorem good_4194304 {b : ℕ} (hb : 5≤b) : Good b 4194304 := by
  change Good b (2^22)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (5^1*838861)
  refine factor (P:=Good b) (e:=1) (w:=838861) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (397^1*2113)
  refine factor (P:=Good b) (e:=1) (w:=2113) prime_397 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_397 (by omega)
  change Factors (Good b) (2113^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_2113 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2113 (by omega)
  exact one _

private theorem good_8388608 {b : ℕ} (hb : 3≤b) : Good b 8388608 := by
  change Good b (2^23)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*2796203)
  refine factor (P:=Good b) (e:=1) (w:=2796203) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (2796203^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_2796203 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2796203 (by omega)
  exact one _

private theorem good_16777216 {b : ℕ} (hb : 13≤b) : Good b 16777216 := by
  change Good b (2^24)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (97^1*172961)
  refine factor (P:=Good b) (e:=1) (w:=172961) prime_97 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_97 (by omega)
  change Factors (Good b) (257^1*673)
  refine factor (P:=Good b) (e:=1) (w:=673) prime_257 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_257 (by omega)
  change Factors (Good b) (673^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_673 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_673 (by omega)
  exact one _

private theorem good_33554432 {b : ℕ} (hb : 13≤b) : Good b 33554432 := by
  change Good b (2^25)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*11184811)
  refine factor (P:=Good b) (e:=1) (w:=11184811) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (11^1*1016801)
  refine factor (P:=Good b) (e:=1) (w:=1016801) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (251^1*4051)
  refine factor (P:=Good b) (e:=1) (w:=4051) prime_251 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_251 (by omega)
  change Factors (Good b) (4051^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_4051 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_4051 (by omega)
  exact one _

private theorem good_67108864 {b : ℕ} (hb : 3≤b) : Good b 67108864 := by
  change Good b (2^26)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (5^1*13421773)
  refine factor (P:=Good b) (e:=1) (w:=13421773) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (53^1*253241)
  refine factor (P:=Good b) (e:=1) (w:=253241) prime_53 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_53 (by omega)
  change Factors (Good b) (157^1*1613)
  refine factor (P:=Good b) (e:=1) (w:=1613) prime_157 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_157 (by omega)
  change Factors (Good b) (1613^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1613 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1613 (by omega)
  exact one _

private theorem good_134217728 {b : ℕ} (hb : 3≤b) : Good b 134217728 := by
  change Good b (2^27)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^4*1657009)
  refine factor (P:=Good b) (e:=4) (w:=1657009) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_81 (by omega)
  change Factors (Good b) (19^1*87211)
  refine factor (P:=Good b) (e:=1) (w:=87211) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  change Factors (Good b) (87211^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_87211 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_87211 (by omega)
  exact one _

private theorem good_268435456 {b : ℕ} (hb : 11≤b) : Good b 268435456 := by
  change Good b (2^28)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (17^1*15790321)
  refine factor (P:=Good b) (e:=1) (w:=15790321) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  change Factors (Good b) (15790321^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_15790321 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_15790321 (by omega)
  exact one _

private theorem good_536870912 {b : ℕ} (_hb : 0≤b) : Good b 536870912 := by
  change Good b (2^29)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*178956971)
  refine factor (P:=Good b) (e:=1) (w:=178956971) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (59^1*3033169)
  refine factor (P:=Good b) (e:=1) (w:=3033169) prime_59 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_59 (by omega)
  change Factors (Good b) (3033169^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_3033169 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3033169 (by omega)
  exact one _

private theorem good_1073741824 {b : ℕ} (hb : 5≤b) : Good b 1073741824 := by
  change Good b (2^30)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (5^2*42949673)
  refine factor (P:=Good b) (e:=2) (w:=42949673) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_25 (by omega)
  change Factors (Good b) (13^1*3303821)
  refine factor (P:=Good b) (e:=1) (w:=3303821) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (41^1*80581)
  refine factor (P:=Good b) (e:=1) (w:=80581) prime_41 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_41 (by omega)
  change Factors (Good b) (61^1*1321)
  refine factor (P:=Good b) (e:=1) (w:=1321) prime_61 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_61 (by omega)
  change Factors (Good b) (1321^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1321 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1321 (by omega)
  exact one _

private theorem good_2147483648 {b : ℕ} (_hb : 0≤b) : Good b 2147483648 := by
  change Good b (2^31)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*715827883)
  refine factor (P:=Good b) (e:=1) (w:=715827883) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (715827883^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_715827883 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_715827883 (by omega)
  exact one _

private theorem good_4294967296 {b : ℕ} (hb : 5≤b) : Good b 4294967296 := by
  change Good b (2^32)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (641^1*6700417)
  refine factor (P:=Good b) (e:=1) (w:=6700417) prime_641 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_641 (by omega)
  change Factors (Good b) (6700417^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_6700417 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_6700417 (by omega)
  exact one _

private theorem good_8589934592 {b : ℕ} (hb : 5≤b) : Good b 8589934592 := by
  change Good b (2^33)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^2*954437177)
  refine factor (P:=Good b) (e:=2) (w:=954437177) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (67^1*14245331)
  refine factor (P:=Good b) (e:=1) (w:=14245331) prime_67 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_67 (by omega)
  change Factors (Good b) (683^1*20857)
  refine factor (P:=Good b) (e:=1) (w:=20857) prime_683 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_683 (by omega)
  change Factors (Good b) (20857^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_20857 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_20857 (by omega)
  exact one _

private theorem good_17179869184 {b : ℕ} (hb : 3≤b) : Good b 17179869184 := by
  change Good b (2^34)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (5^1*3435973837)
  refine factor (P:=Good b) (e:=1) (w:=3435973837) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (137^1*25080101)
  refine factor (P:=Good b) (e:=1) (w:=25080101) prime_137 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_137 (by omega)
  change Factors (Good b) (953^1*26317)
  refine factor (P:=Good b) (e:=1) (w:=26317) prime_953 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_953 (by omega)
  change Factors (Good b) (26317^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_26317 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_26317 (by omega)
  exact one _

private theorem good_34359738368 {b : ℕ} (_hb : 0≤b) : Good b 34359738368 := by
  change Good b (2^35)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*11453246123)
  refine factor (P:=Good b) (e:=1) (w:=11453246123) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (11^1*1041204193)
  refine factor (P:=Good b) (e:=1) (w:=1041204193) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (43^1*24214051)
  refine factor (P:=Good b) (e:=1) (w:=24214051) prime_43 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43 (by omega)
  change Factors (Good b) (281^1*86171)
  refine factor (P:=Good b) (e:=1) (w:=86171) prime_281 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_281 (by omega)
  change Factors (Good b) (86171^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_86171 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_86171 (by omega)
  exact one _

private theorem good_68719476736 {b : ℕ} (hb : 11≤b) : Good b 68719476736 := by
  change Good b (2^36)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (17^1*4042322161)
  refine factor (P:=Good b) (e:=1) (w:=4042322161) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  change Factors (Good b) (241^1*16773121)
  refine factor (P:=Good b) (e:=1) (w:=16773121) prime_241 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_241 (by omega)
  change Factors (Good b) (433^1*38737)
  refine factor (P:=Good b) (e:=1) (w:=38737) prime_433 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_433 (by omega)
  change Factors (Good b) (38737^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_38737 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_38737 (by omega)
  exact one _

private theorem good_137438953472 {b : ℕ} (hb : 17≤b) : Good b 137438953472 := by
  change Good b (2^37)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*45812984491)
  refine factor (P:=Good b) (e:=1) (w:=45812984491) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (1777^1*25781083)
  refine factor (P:=Good b) (e:=1) (w:=25781083) prime_1777 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1777 (by omega)
  change Factors (Good b) (25781083^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_25781083 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_25781083 (by omega)
  exact one _

private theorem good_274877906944 {b : ℕ} (hb : 5≤b) : Good b 274877906944 := by
  change Good b (2^38)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (5^1*54975581389)
  refine factor (P:=Good b) (e:=1) (w:=54975581389) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (229^1*240068041)
  refine factor (P:=Good b) (e:=1) (w:=240068041) prime_229 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_229 (by omega)
  change Factors (Good b) (457^1*525313)
  refine factor (P:=Good b) (e:=1) (w:=525313) prime_457 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_457 (by omega)
  change Factors (Good b) (525313^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_525313 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_525313 (by omega)
  exact one _

private theorem good_549755813888 {b : ℕ} (hb : 3≤b) : Good b 549755813888 := by
  change Good b (2^39)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^2*61083979321)
  refine factor (P:=Good b) (e:=2) (w:=61083979321) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (2731^1*22366891)
  refine factor (P:=Good b) (e:=1) (w:=22366891) prime_2731 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2731 (by omega)
  change Factors (Good b) (22366891^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_22366891 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_22366891 (by omega)
  exact one _

private theorem good_1099511627776 {b : ℕ} (hb : 3≤b) : Good b 1099511627776 := by
  change Good b (2^40)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (257^1*4278255361)
  refine factor (P:=Good b) (e:=1) (w:=4278255361) prime_257 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_257 (by omega)
  change Factors (Good b) (4278255361^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_4278255361 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_4278255361 (by omega)
  exact one _

private theorem good_2199023255552 {b : ℕ} (hb : 3≤b) : Good b 2199023255552 := by
  change Good b (2^41)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*733007751851)
  refine factor (P:=Good b) (e:=1) (w:=733007751851) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (83^1*8831418697)
  refine factor (P:=Good b) (e:=1) (w:=8831418697) prime_83 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_83 (by omega)
  change Factors (Good b) (8831418697^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_8831418697 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_8831418697 (by omega)
  exact one _

private theorem good_4398046511104 {b : ℕ} (hb : 17≤b) : Good b 4398046511104 := by
  change Good b (2^42)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (5^1*879609302221)
  refine factor (P:=Good b) (e:=1) (w:=879609302221) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (13^1*67662254017)
  refine factor (P:=Good b) (e:=1) (w:=67662254017) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (29^1*2333181173)
  refine factor (P:=Good b) (e:=1) (w:=2333181173) prime_29 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_29 (by omega)
  change Factors (Good b) (113^1*20647621)
  refine factor (P:=Good b) (e:=1) (w:=20647621) prime_113 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_113 (by omega)
  change Factors (Good b) (1429^1*14449)
  refine factor (P:=Good b) (e:=1) (w:=14449) prime_1429 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1429 (by omega)
  change Factors (Good b) (14449^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_14449 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_14449 (by omega)
  exact one _

private theorem good_8796093022208 {b : ℕ} (hb : 3≤b) : Good b 8796093022208 := by
  change Good b (2^43)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*2932031007403)
  refine factor (P:=Good b) (e:=1) (w:=2932031007403) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (2932031007403^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_2932031007403 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2932031007403 (by omega)
  exact one _

private theorem good_17592186044416 {b : ℕ} (hb : 3≤b) : Good b 17592186044416 := by
  change Good b (2^44)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (17^1*1034834473201)
  refine factor (P:=Good b) (e:=1) (w:=1034834473201) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  change Factors (Good b) (353^1*2931542417)
  refine factor (P:=Good b) (e:=1) (w:=2931542417) prime_353 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_353 (by omega)
  change Factors (Good b) (2931542417^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_2931542417 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2931542417 (by omega)
  exact one _

private theorem good_35184372088832 {b : ℕ} (hb : 11≤b) : Good b 35184372088832 := by
  change Good b (2^45)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^3*1303124892179)
  refine factor (P:=Good b) (e:=3) (w:=1303124892179) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_27 (by omega)
  change Factors (Good b) (11^1*118465899289)
  refine factor (P:=Good b) (e:=1) (w:=118465899289) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_11 (by omega)
  change Factors (Good b) (19^1*6235047331)
  refine factor (P:=Good b) (e:=1) (w:=6235047331) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  change Factors (Good b) (331^1*18837001)
  refine factor (P:=Good b) (e:=1) (w:=18837001) prime_331 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_331 (by omega)
  change Factors (Good b) (18837001^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_18837001 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_18837001 (by omega)
  exact one _

private theorem good_70368744177664 {b : ℕ} (hb : 13≤b) : Good b 70368744177664 := by
  change Good b (2^46)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (5^1*14073748835533)
  refine factor (P:=Good b) (e:=1) (w:=14073748835533) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (277^1*50807757529)
  refine factor (P:=Good b) (e:=1) (w:=50807757529) prime_277 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_277 (by omega)
  change Factors (Good b) (1013^1*50155733)
  refine factor (P:=Good b) (e:=1) (w:=50155733) prime_1013 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1013 (by omega)
  change Factors (Good b) (1657^1*30269)
  refine factor (P:=Good b) (e:=1) (w:=30269) prime_1657 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1657 (by omega)
  change Factors (Good b) (30269^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_30269 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_30269 (by omega)
  exact one _

private theorem good_140737488355328 {b : ℕ} (hb : 7≤b) : Good b 140737488355328 := by
  change Good b (2^47)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*46912496118443)
  refine factor (P:=Good b) (e:=1) (w:=46912496118443) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (283^1*165768537521)
  refine factor (P:=Good b) (e:=1) (w:=165768537521) prime_283 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_283 (by omega)
  change Factors (Good b) (165768537521^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_165768537521 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_165768537521 (by omega)
  exact one _

private theorem good_281474976710656 {b : ℕ} (hb : 7≤b) : Good b 281474976710656 := by
  change Good b (2^48)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (193^1*1458419568449)
  refine factor (P:=Good b) (e:=1) (w:=1458419568449) prime_193 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_193 (by omega)
  change Factors (Good b) (65537^1*22253377)
  refine factor (P:=Good b) (e:=1) (w:=22253377) prime_65537 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_65537 (by omega)
  change Factors (Good b) (22253377^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_22253377 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_22253377 (by omega)
  exact one _

private theorem good_562949953421312 {b : ℕ} (hb : 19≤b) : Good b 562949953421312 := by
  change Good b (2^49)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*187649984473771)
  refine factor (P:=Good b) (e:=1) (w:=187649984473771) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (43^1*4363953127297)
  refine factor (P:=Good b) (e:=1) (w:=4363953127297) prime_43 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43 (by omega)
  change Factors (Good b) (4363953127297^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_4363953127297 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_4363953127297 (by omega)
  exact one _

private theorem good_1125899906842624 {b : ℕ} (hb : 13≤b) : Good b 1125899906842624 := by
  change Good b (2^50)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (5^3*9007199254741)
  refine factor (P:=Good b) (e:=3) (w:=9007199254741) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_125 (by omega)
  change Factors (Good b) (41^1*219687786701)
  refine factor (P:=Good b) (e:=1) (w:=219687786701) prime_41 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_41 (by omega)
  change Factors (Good b) (101^1*2175126601)
  refine factor (P:=Good b) (e:=1) (w:=2175126601) prime_101 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_101 (by omega)
  change Factors (Good b) (8101^1*268501)
  refine factor (P:=Good b) (e:=1) (w:=268501) prime_8101 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_8101 (by omega)
  change Factors (Good b) (268501^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_268501 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_268501 (by omega)
  exact one _

private theorem good_2251799813685248 {b : ℕ} (hb : 3≤b) : Good b 2251799813685248 := by
  change Good b (2^51)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^2*250199979298361)
  refine factor (P:=Good b) (e:=2) (w:=250199979298361) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (307^1*814983645923)
  refine factor (P:=Good b) (e:=1) (w:=814983645923) prime_307 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_307 (by omega)
  change Factors (Good b) (2857^1*285258539)
  refine factor (P:=Good b) (e:=1) (w:=285258539) prime_2857 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2857 (by omega)
  change Factors (Good b) (6529^1*43691)
  refine factor (P:=Good b) (e:=1) (w:=43691) prime_6529 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_6529 (by omega)
  change Factors (Good b) (43691^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_43691 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43691 (by omega)
  exact one _

private theorem good_4503599627370496 {b : ℕ} (hb : 13≤b) : Good b 4503599627370496 := by
  change Good b (2^52)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (17^1*264917625139441)
  refine factor (P:=Good b) (e:=1) (w:=264917625139441) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  change Factors (Good b) (858001^1*308761441)
  refine factor (P:=Good b) (e:=1) (w:=308761441) prime_858001 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_858001 (by omega)
  change Factors (Good b) (308761441^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_308761441 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_308761441 (by omega)
  exact one _

private theorem good_9007199254740992 {b : ℕ} (hb : 3≤b) : Good b 9007199254740992 := by
  change Good b (2^53)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*3002399751580331)
  refine factor (P:=Good b) (e:=1) (w:=3002399751580331) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (107^1*28059810762433)
  refine factor (P:=Good b) (e:=1) (w:=28059810762433) prime_107 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_107 (by omega)
  change Factors (Good b) (28059810762433^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_28059810762433 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_28059810762433 (by omega)
  exact one _

private theorem good_18014398509481984 {b : ℕ} (hb : 3≤b) : Good b 18014398509481984 := by
  change Good b (2^54)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (5^1*3602879701896397)
  refine factor (P:=Good b) (e:=1) (w:=3602879701896397) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (13^1*277144592453569)
  refine factor (P:=Good b) (e:=1) (w:=277144592453569) prime_13 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_13 (by omega)
  change Factors (Good b) (37^1*7490394390637)
  refine factor (P:=Good b) (e:=1) (w:=7490394390637) prime_37 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_37 (by omega)
  change Factors (Good b) (109^1*68719214593)
  refine factor (P:=Good b) (e:=1) (w:=68719214593) prime_109 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_109 (by omega)
  change Factors (Good b) (246241^1*279073)
  refine factor (P:=Good b) (e:=1) (w:=279073) prime_246241 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_246241 (by omega)
  change Factors (Good b) (279073^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_279073 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_279073 (by omega)
  exact one _

private theorem good_36028797018963968 {b : ℕ} (hb : 11≤b) : Good b 36028797018963968 := by
  change Good b (2^55)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*12009599006321323)
  refine factor (P:=Good b) (e:=1) (w:=12009599006321323) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (11^2*99252884349763)
  refine factor (P:=Good b) (e:=2) (w:=99252884349763) prime_11 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_121 (by omega)
  change Factors (Good b) (683^1*145319010761)
  refine factor (P:=Good b) (e:=1) (w:=145319010761) prime_683 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_683 (by omega)
  change Factors (Good b) (2971^1*48912491)
  refine factor (P:=Good b) (e:=1) (w:=48912491) prime_2971 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2971 (by omega)
  change Factors (Good b) (48912491^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_48912491 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_48912491 (by omega)
  exact one _

private theorem good_72057594037927936 {b : ℕ} (hb : 5≤b) : Good b 72057594037927936 := by
  change Good b (2^56)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (257^1*280379743338241)
  refine factor (P:=Good b) (e:=1) (w:=280379743338241) prime_257 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_257 (by omega)
  change Factors (Good b) (5153^1*54410972897)
  refine factor (P:=Good b) (e:=1) (w:=54410972897) prime_5153 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5153 (by omega)
  change Factors (Good b) (54410972897^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_54410972897 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_54410972897 (by omega)
  exact one _

private theorem good_144115188075855872 {b : ℕ} (hb : 3≤b) : Good b 144115188075855872 := by
  change Good b (2^57)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^2*16012798675095097)
  refine factor (P:=Good b) (e:=2) (w:=16012798675095097) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_9 (by omega)
  change Factors (Good b) (571^1*28043430254107)
  refine factor (P:=Good b) (e:=1) (w:=28043430254107) prime_571 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_571 (by omega)
  change Factors (Good b) (174763^1*160465489)
  refine factor (P:=Good b) (e:=1) (w:=160465489) prime_174763 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_174763 (by omega)
  change Factors (Good b) (160465489^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_160465489 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_160465489 (by omega)
  exact one _

private theorem good_288230376151711744 {b : ℕ} (hb : 13≤b) : Good b 288230376151711744 := by
  change Good b (2^58)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (5^1*57646075230342349)
  refine factor (P:=Good b) (e:=1) (w:=57646075230342349) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (107367629^1*536903681)
  refine factor (P:=Good b) (e:=1) (w:=536903681) prime_107367629 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_107367629 (by omega)
  change Factors (Good b) (536903681^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_536903681 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_536903681 (by omega)
  exact one _

private theorem good_576460752303423488 {b : ℕ} (hb : 5≤b) : Good b 576460752303423488 := by
  change Good b (2^59)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*192153584101141163)
  refine factor (P:=Good b) (e:=1) (w:=192153584101141163) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (2833^1*67826891670011)
  refine factor (P:=Good b) (e:=1) (w:=67826891670011) prime_2833 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_2833 (by omega)
  change Factors (Good b) (37171^1*1824726041)
  refine factor (P:=Good b) (e:=1) (w:=1824726041) prime_37171 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_37171 (by omega)
  change Factors (Good b) (1824726041^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_1824726041 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_1824726041 (by omega)
  exact one _

private theorem good_1152921504606846976 {b : ℕ} (hb : 11≤b) : Good b 1152921504606846976 := by
  change Good b (2^60)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (17^1*67818912035696881)
  refine factor (P:=Good b) (e:=1) (w:=67818912035696881) prime_17 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_17 (by omega)
  change Factors (Good b) (241^1*281406274007041)
  refine factor (P:=Good b) (e:=1) (w:=281406274007041) prime_241 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_241 (by omega)
  change Factors (Good b) (61681^1*4562284561)
  refine factor (P:=Good b) (e:=1) (w:=4562284561) prime_61681 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_61681 (by omega)
  change Factors (Good b) (4562284561^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_4562284561 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_4562284561 (by omega)
  exact one _

private theorem good_2305843009213693952 {b : ℕ} (hb : 5≤b) : Good b 2305843009213693952 := by
  change Good b (2^61)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^1*768614336404564651)
  refine factor (P:=Good b) (e:=1) (w:=768614336404564651) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_3 (by omega)
  change Factors (Good b) (768614336404564651^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_768614336404564651 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_768614336404564651 (by omega)
  exact one _

private theorem good_4611686018427387904 {b : ℕ} (hb : 5≤b) : Good b 4611686018427387904 := by
  change Good b (2^62)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (5^1*922337203685477581)
  refine factor (P:=Good b) (e:=1) (w:=922337203685477581) prime_5 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5 (by omega)
  change Factors (Good b) (5581^1*165263788512001)
  refine factor (P:=Good b) (e:=1) (w:=165263788512001) prime_5581 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5581 (by omega)
  change Factors (Good b) (8681^1*19037413721)
  refine factor (P:=Good b) (e:=1) (w:=19037413721) prime_8681 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_8681 (by omega)
  change Factors (Good b) (49477^1*384773)
  refine factor (P:=Good b) (e:=1) (w:=384773) prime_49477 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_49477 (by omega)
  change Factors (Good b) (384773^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_384773 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_384773 (by omega)
  exact one _

private theorem good_9223372036854775808 {b : ℕ} (hb : 7≤b) : Good b 9223372036854775808 := by
  change Good b (2^63)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (3^3*341606371735362067)
  refine factor (P:=Good b) (e:=3) (w:=341606371735362067) prime_3 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_27 (by omega)
  change Factors (Good b) (19^1*17979282722913793)
  refine factor (P:=Good b) (e:=1) (w:=17979282722913793) prime_19 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_19 (by omega)
  change Factors (Good b) (43^1*418122854021251)
  refine factor (P:=Good b) (e:=1) (w:=418122854021251) prime_43 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_43 (by omega)
  change Factors (Good b) (5419^1*77158673929)
  refine factor (P:=Good b) (e:=1) (w:=77158673929) prime_5419 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_5419 (by omega)
  change Factors (Good b) (77158673929^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_77158673929 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_77158673929 (by omega)
  exact one _

private theorem good_18446744073709551616 {b : ℕ} (hb : 43≤b) : Good b 18446744073709551616 := by
  change Good b (2^64)
  apply checkNode prime_2 (Or.inr (Or.inr rfl))
  change Factors (Good b) (274177^1*67280421310721)
  refine factor (P:=Good b) (e:=1) (w:=67280421310721) prime_274177 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_274177 (by omega)
  change Factors (Good b) (67280421310721^1*1)
  refine factor (P:=Good b) (e:=1) (w:=1) prime_67280421310721 (by decide) (by decide) ?_ ?_
  · exact fun _ => good_67280421310721 (by omega)
  exact one _

theorem root_3 {e : ℕ} (he : 1≤e) (cap : e≤7) : Good 3 (3^e) := by
  interval_cases e
  · exact good_3 (by decide)
  · exact good_9 (by decide)
  · exact good_27 (by decide)
  · exact good_81 (by decide)
  · exact good_243 (by decide)
  · exact good_729 (by decide)
  · exact good_2187 (by decide)

theorem root_5 {e : ℕ} (he : 1≤e) (cap : e≤11) : Good 5 (5^e) := by
  interval_cases e
  · exact good_5 (by decide)
  · exact good_25 (by decide)
  · exact good_125 (by decide)
  · exact good_625 (by decide)
  · exact good_3125 (by decide)
  · exact good_15625 (by decide)
  · exact good_78125 (by decide)
  · exact good_390625 (by decide)
  · exact good_1953125 (by decide)
  · exact good_9765625 (by decide)
  · exact good_48828125 (by decide)

theorem root_7 {e : ℕ} (he : 1≤e) (cap : e≤9) : Good 7 (7^e) := by
  interval_cases e
  · exact good_7 (by decide)
  · exact good_49 (by decide)
  · exact good_343 (by decide)
  · exact good_2401 (by decide)
  · exact good_16807 (by decide)
  · exact good_117649 (by decide)
  · exact good_823543 (by decide)
  · exact good_5764801 (by decide)
  · exact good_40353607 (by decide)

theorem root_11 {e : ℕ} (he : 1≤e) (cap : e≤7) : Good 11 (11^e) := by
  interval_cases e
  · exact good_11 (by decide)
  · exact good_121 (by decide)
  · exact good_1331 (by decide)
  · exact good_14641 (by decide)
  · exact good_161051 (by decide)
  · exact good_1771561 (by decide)
  · exact good_19487171 (by decide)

theorem root_13 {e : ℕ} (he : 1≤e) (cap : e≤7) : Good 13 (13^e) := by
  interval_cases e
  · exact good_13 (by decide)
  · exact good_169 (by decide)
  · exact good_2197 (by decide)
  · exact good_28561 (by decide)
  · exact good_371293 (by decide)
  · exact good_4826809 (by decide)
  · exact good_62748517 (by decide)

theorem root_17 {e : ℕ} (he : 1≤e) (cap : e≤6) : Good 17 (17^e) := by
  interval_cases e
  · exact good_17 (by decide)
  · exact good_289 (by decide)
  · exact good_4913 (by decide)
  · exact good_83521 (by decide)
  · exact good_1419857 (by decide)
  · exact good_24137569 (by decide)

theorem root_19 {e : ℕ} (he : 1≤e) (cap : e≤6) : Good 19 (19^e) := by
  interval_cases e
  · exact good_19 (by decide)
  · exact good_361 (by decide)
  · exact good_6859 (by decide)
  · exact good_130321 (by decide)
  · exact good_2476099 (by decide)
  · exact good_47045881 (by decide)

theorem root_23 {e : ℕ} (he : 1≤e) (cap : e≤5) : Good 23 (23^e) := by
  interval_cases e
  · exact good_23 (by decide)
  · exact good_529 (by decide)
  · exact good_12167 (by decide)
  · exact good_279841 (by decide)
  · exact good_6436343 (by decide)

theorem root_29 {e : ℕ} (he : 1≤e) (cap : e≤5) : Good 29 (29^e) := by
  interval_cases e
  · exact good_29 (by decide)
  · exact good_841 (by decide)
  · exact good_24389 (by decide)
  · exact good_707281 (by decide)
  · exact good_20511149 (by decide)

theorem root_31 {e : ℕ} (he : 1≤e) (cap : e≤5) : Good 31 (31^e) := by
  interval_cases e
  · exact good_31 (by decide)
  · exact good_961 (by decide)
  · exact good_29791 (by decide)
  · exact good_923521 (by decide)
  · exact good_28629151 (by decide)

def window (r e : ℕ) : Prop :=
  (r=3 ∧ e≤7) ∨ (r=5 ∧ e≤11) ∨ (r=7 ∧ e≤9) ∨ (r=11 ∧ e≤7) ∨ (r=13 ∧ e≤7) ∨ (r=17 ∧ e≤6) ∨ (r=19 ∧ e≤6) ∨ (r=23 ∧ e≤5) ∨ (r=29 ∧ e≤5) ∨ (r=31 ∧ e≤5)

/-- For a square witness on an actual ascent path, none of these
terminal powers can have base smaller than the initial witness. -/
theorem exclude_window {n p k r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pm : p ∈ n.primeFactors.erase 2) (sq : p^2 ∣ V n p)
    (path : Relation.ReflTransGen (Edge n) (p,0) (r,k))
    (rm : r ∈ n.primeFactors.erase 2) (h : window r (n.factorization r)) : p≤r := by
  have m := Finset.mem_of_mem_erase rm
  have pos := (Nat.prime_of_mem_primeFactors m).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors m)
  apply trace hn pm path sq
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact root_3 pos h
  · exact root_5 pos h
  · exact root_7 pos h
  · exact root_11 pos h
  · exact root_13 pos h
  · exact root_17 pos h
  · exact root_19 pos h
  · exact root_23 pos h
  · exact root_29 pos h
  · exact root_31 pos h

#print axioms exclude_window

/-- Upper limit on an odd square base in the arithmetic descent tree
from each binary component with exponent from 1 through 64. -/
def binaryBound (a : ℕ) : ℕ :=
  if a ∈ ({1,2,5,6,7,8,14,17,18,19,29,31,35} : Finset ℕ) then 0 else
  if a ∈ ({3,4,9,11,13,15,16,20,21,23,26,27,34,39,40,41,43,44,51,53,54,57} : Finset ℕ) then 3 else
  if a ∈ ({10,22,30,32,33,38,56,59,61,62} : Finset ℕ) then 5 else
  if a ∈ ({47,48,63} : Finset ℕ) then 7 else
  if a ∈ ({12,28,36,45,55,60} : Finset ℕ) then 11 else
  if a ∈ ({24,25,46,50,52,58} : Finset ℕ) then 13 else
  if a ∈ ({37,42} : Finset ℕ) then 17 else
  if a ∈ ({49} : Finset ℕ) then 19 else
  43

theorem binary_table {a : ℕ} (pos : 1≤a) (small : a≤64) : Good (binaryBound a) (2^a) := by
  interval_cases a
  · exact good_2 (by decide)
  · exact good_4 (by decide)
  · exact good_8 (by decide)
  · exact good_16 (by decide)
  · exact good_32 (by decide)
  · exact good_64 (by decide)
  · exact good_128 (by decide)
  · exact good_256 (by decide)
  · exact good_512 (by decide)
  · exact good_1024 (by decide)
  · exact good_2048 (by decide)
  · exact good_4096 (by decide)
  · exact good_8192 (by decide)
  · exact good_16384 (by decide)
  · exact good_32768 (by decide)
  · exact good_65536 (by decide)
  · exact good_131072 (by decide)
  · exact good_262144 (by decide)
  · exact good_524288 (by decide)
  · exact good_1048576 (by decide)
  · exact good_2097152 (by decide)
  · exact good_4194304 (by decide)
  · exact good_8388608 (by decide)
  · exact good_16777216 (by decide)
  · exact good_33554432 (by decide)
  · exact good_67108864 (by decide)
  · exact good_134217728 (by decide)
  · exact good_268435456 (by decide)
  · exact good_536870912 (by decide)
  · exact good_1073741824 (by decide)
  · exact good_2147483648 (by decide)
  · exact good_4294967296 (by decide)
  · exact good_8589934592 (by decide)
  · exact good_17179869184 (by decide)
  · exact good_34359738368 (by decide)
  · exact good_68719476736 (by decide)
  · exact good_137438953472 (by decide)
  · exact good_274877906944 (by decide)
  · exact good_549755813888 (by decide)
  · exact good_1099511627776 (by decide)
  · exact good_2199023255552 (by decide)
  · exact good_4398046511104 (by decide)
  · exact good_8796093022208 (by decide)
  · exact good_17592186044416 (by decide)
  · exact good_35184372088832 (by decide)
  · exact good_70368744177664 (by decide)
  · exact good_140737488355328 (by decide)
  · exact good_281474976710656 (by decide)
  · exact good_562949953421312 (by decide)
  · exact good_1125899906842624 (by decide)
  · exact good_2251799813685248 (by decide)
  · exact good_4503599627370496 (by decide)
  · exact good_9007199254740992 (by decide)
  · exact good_18014398509481984 (by decide)
  · exact good_36028797018963968 (by decide)
  · exact good_72057594037927936 (by decide)
  · exact good_144115188075855872 (by decide)
  · exact good_288230376151711744 (by decide)
  · exact good_576460752303423488 (by decide)
  · exact good_1152921504606846976 (by decide)
  · exact good_2305843009213693952 (by decide)
  · exact good_4611686018427387904 (by decide)
  · exact good_9223372036854775808 (by decide)
  · exact good_18446744073709551616 (by decide)

/-- The bound concerns every certified binary-rooted square, including
when other odd primes have shared suppliers. -/
theorem from_binary {n p k r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pm : p ∈ n.primeFactors.erase 2) (path : Relation.ReflTransGen (Edge n) (p,0) (r,k))
    (sq : p^2 ∣ V n p) (rm : r ∈ n.primeFactors.erase 2) (seed : V n r ∣ 1+V n 2)
    (pos : 1≤n.factorization 2) (small : n.factorization 2≤64) : p≤binaryBound (n.factorization 2) :=
  binary_trace hn pm path sq rm seed (binary_table pos small)

#print axioms from_binary

/-- A bound independent of n, p, path length and all other components
for the binary-root case throughout 1 <= v_2(n) <= 64. -/
theorem bounded_binary_witness {n p q k r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (odd : p≠2) (hq : q ∈ n.primeFactors) (sq : p^2 ∣ 1+V n q)
    (path : Relation.ReflTransGen (Edge n) (p,0) (r,k))
    (rm : r ∈ n.primeFactors.erase 2) (seed : V n r ∣ 1+V n 2)
    (pos : 1≤n.factorization 2) (small : n.factorization 2≤64) : p≤43 := by
  obtain ⟨pm,full⟩ := observed hn pp odd hq sq
  apply (from_binary hn pm path full rm seed pos small).trans
  unfold binaryBound
  repeat' first | split | decide

#print axioms bounded_binary_witness
end SquareRootTable
