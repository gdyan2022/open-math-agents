import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4
import Mathlib

/-! Trace a full odd prime-power component back to its first shared prime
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

end SquareAscent
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4.H1 := by
  intro n hn
  exact fun p hp => SquareAscent.classify hn hp
