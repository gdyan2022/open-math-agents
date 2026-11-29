import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1
import Mathlib

/-! Integer balances for single-shift square witnesses in unitary perfect
numbers. Write V(s)=s^v_s(n), u(s,p)=v_p(1+V(s)) for an odd recipient p.
At moment j>=1 the entry is (p^u(s,p)-1)^j. Rows range over the sources
and columns over the odd primes dividing n. For every j the full sum T obeys

  (2^j-1)*T + sum of odd row losses = 2^j*(binary row) + sum of column defects.

The row loss is (V(s)-1)^j minus 2^j times its row. The column defect is
(V(p)-1)^j minus its column. Each loss and defect is nonnegative, and a
column defect can be nonzero only when its odd prime has multiple suppliers.
Every occurrence of an odd prime square consumes a separate positive entry.
At the first moment p^2-1 is at most the binary row plus all shared defects.
These quantities may vary with n.

The ascent certificate is included for comparison with reduction #90226.
The unitary divisor product and single-shift square formulation come from
the ancestors of #45416 and @ryansolves. The odd dependency graph and its
incoming valuations also appear in Maciejewski, arXiv:2605.20475v2, sec. 1.1.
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

/- A global balance for all single-shift square witnesses, allowing the
same prime to occur in several source shifts. -/
namespace SquareAllSources
open Finset SquareAscent

def O (n : ℕ) := n.primeFactors.erase 2
def part (n s p : ℕ) := p ^ (1+V n s).factorization p
def entry (n j s p : ℕ) := (part n s p-1)^j
def row (n j s : ℕ) := ∑ p ∈ O n, entry n j s p
def col (n j p : ℕ) := ∑ s ∈ n.primeFactors, entry n j s p
def total (n j : ℕ) := ∑ p ∈ O n, col n j p
def defect (n j p : ℕ) := (V n p-1)^j-col n j p
def loss (n j s : ℕ) := (V n s-1)^j-2^j*row n j s

private theorem sum_excess {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (pos : ∀ i ∈ S, 0<f i) {j : ℕ} (hj : j≠0) :
    ∑ i ∈ S,(f i-1)^j ≤ ((∏ i ∈ S,f i)-1)^j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hj]
  | @insert i S hi ih =>
    have pp (t) (ht : t ∈ S) := pos t (mem_insert_of_mem ht)
    have fp := pos i (mem_insert_self i S)
    have ps : 0<∏t∈S,f t := Finset.prod_pos pp
    have single : (f i-1)+((∏t∈S,f t)-1) ≤ f i*(∏t∈S,f t)-1 := by
      have general {x y : ℕ} (hx : 0<x) (hy : 0<y) : (x-1)+(y-1)≤x*y-1 := by
        obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
        obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
        simp only [Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ]
        omega
      exact general fp ps
    rw [sum_insert hi,prod_insert hi]
    exact ((Nat.add_le_add_left (ih pp) _).trans (pow_add_pow_le (Nat.zero_le _)
      (Nat.zero_le _) hj)).trans (Nat.pow_le_pow_left single _)

private theorem row_info (n s : ℕ) :
    (∏ p ∈ O n,part n s p) ∣ 1+V n s ∧ Odd (∏ p ∈ O n,part n s p) := by
  classical
  let X := 1+V n s
  let S := (O n).filter (fun p => p ∈ X.primeFactors)
  have dp : (∏p∈S,part n s p) = ∏p∈O n,part n s p := by
    apply prod_subset (filter_subset _ _)
    intro p hp notin
    have out : p ∉ X.primeFactors := fun h => notin (mem_filter.mpr ⟨hp,h⟩)
    have none : X.factorization p=0 := by
      by_contra ne
      exact out (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp),
        by by_contra d; exact ne (Nat.factorization_eq_zero_of_not_dvd d),by dsimp [X]; omega⟩)
    change p^X.factorization p=1
    simp [none]
  constructor
  · rw [←dp]
    calc
      _ ∣ ∏p∈X.primeFactors,p^X.factorization p :=
        prod_dvd_prod_of_subset _ _ _ (fun p h => (mem_filter.mp h).2)
      _ = _ := (Nat.prod_primeFactors_pow_factorization (by dsimp [X]; omega : X≠0)).symm
  · exact prod_induction _ Odd (fun _ _ ox oy => ox.mul oy) (by decide : Odd (1:ℕ))
      (fun p hp => ((Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).odd_of_ne_two
        (ne_of_mem_erase hp)).pow)

private theorem row_cap {n s j : ℕ} (hs : s ∈ O n) (hj : j≠0) :
    2^j*row n j s ≤ (V n s-1)^j := by
  let P := ∏ p ∈ O n,part n s p
  obtain ⟨d,op⟩ := row_info n s
  have os : Odd (V n s) := ((Nat.prime_of_mem_primeFactors (mem_of_mem_erase hs)).odd_of_ne_two
    (ne_of_mem_erase hs)).pow
  have two : 2 ∣ 1+V n s := by obtain ⟨z,h⟩ := os; exact ⟨z+1,by omega⟩
  have big : 2*P ≤ 1+V n s := Nat.le_of_dvd (by omega) (op.coprime_two_left.mul_dvd_of_dvd_of_dvd two d)
  have pp : 0<P := op.pos
  have weight : 2*(P-1)≤V n s-1 := by omega
  have localBound := sum_excess (O n) (part n s) (fun p hp => pow_pos
    (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).pos _) hj
  calc
    _ ≤ 2^j*(P-1)^j := Nat.mul_le_mul_left _ localBound
    _ = (2*(P-1))^j := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left weight _

private theorem valuations {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ O n) :
    ∑s∈n.primeFactors,(1+V n s).factorization p = n.factorization p := by
  have b : ∏s∈n.primeFactors,(1+V n s)=2*n :=
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have eq := congrArg (fun z:ℕ => z.factorization p) b
  simpa only [Nat.factorization_prod_apply (g:=fun q => 1+V n q) (fun _ _ => by omega),
    Nat.factorization_mul (by decide : 2≠0) hn.2.ne',Finsupp.add_apply,
    Nat.prime_two.factorization,Finsupp.single_eq_of_ne (ne_of_mem_erase hp),zero_add] using eq

private theorem col_cap {n j p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ O n) (hj : j≠0) :
    col n j p ≤ (V n p-1)^j := by
  have prod : (∏s∈n.primeFactors,part n s p)=V n p := by
    simp only [part,Finset.prod_pow_eq_pow_sum]
    exact congrArg (p^·) (valuations hn hp)
  exact (sum_excess n.primeFactors (fun s => part n s p)
    (fun _ _ => pow_pos (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).pos _) hj).trans_eq
      (congrArg (fun z => (z-1)^j) prod)

private theorem no_defect {n j p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ O n)
    (hj : j≠0) (alone : ¬Shared n p) : defect n j p=0 := by
  have choose : ∃s∈n.primeFactors,p ∣ 1+V n s := by
    by_contra! miss
    have z : ∑s∈n.primeFactors,(1+V n s).factorization p=0 := sum_eq_zero
      fun s hs => Nat.factorization_eq_zero_of_not_dvd (miss s hs)
    rw [valuations hn hp] at z
    have := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).factorization_pos_of_dvd
      hn.2.ne' (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hp))
    omega
  obtain ⟨s,hs,ds⟩ := choose
  have z (t) (ht : t ∈ n.primeFactors) (ne : t≠s) : (1+V n t).factorization p=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => alone ⟨t,ht,s,hs,ne,d,ds⟩)
  have ve : (1+V n s).factorization p=n.factorization p := by
    rw [←valuations hn hp]
    exact (sum_eq_single s z (fun h => (h hs).elim)).symm
  have eq : col n j p=entry n j s p := sum_eq_single s
    (fun t ht ne => by simp [entry,part,z t ht ne,hj]) (fun h => (h hs).elim)
  unfold defect
  rw [eq]
  change (p^n.factorization p-1)^j-(p^(1+V n s).factorization p-1)^j=0
  rw [ve,Nat.sub_self]

private theorem binary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  by_contra h
  have zero := Nat.factorization_eq_zero_of_not_dvd (fun d => h
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,hn.2.ne'⟩))
  rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with rfl|rfl|rfl <;>
    exact h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by decide,by decide⟩)

noncomputable def sharedPrimes (n : ℕ) : Finset ℕ := by
  classical
  exact (O n).filter (Shared n)

/-- A balance with nonnegative losses, valid at every positive integer moment.
Only shared odd primes can contribute a column defect. Each source-receiver
pair appears once, even when several shifts are divisible by the same square. -/
theorem accounting {n j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hj : j≠0) :
    (2^j-1)*total n j + ∑s∈O n,loss n j s =
      2^j*row n j 2 + ∑p∈sharedPrimes n,defect n j p := by
  classical
  have two := binary hn
  have byRow : total n j = row n j 2 + ∑s∈O n,row n j s := by
    unfold total col
    rw [sum_comm,←add_sum_erase n.primeFactors (fun s => ∑ p ∈ O n,entry n j s p) two]
    rfl
  have columns : (∑p∈O n,(V n p-1)^j) = total n j + ∑p∈sharedPrimes n,defect n j p := by
    have narrow : (∑p∈sharedPrimes n,defect n j p) = ∑p∈O n,defect n j p := by
      apply sum_subset (filter_subset _ _)
      intro p hp outside
      exact no_defect hn hp hj (fun h => outside (mem_filter.mpr ⟨hp,h⟩))
    rw [narrow,total,←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    exact (Nat.add_sub_of_le (col_cap hn hp hj)).symm
  have rows : (∑s∈O n,(V n s-1)^j) = 2^j*(∑s∈O n,row n j s) + ∑s∈O n,loss n j s := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    exact (Nat.add_sub_of_le (row_cap hs hj)).symm
  have scaled := congrArg (fun x => 2^j*x) byRow
  simp only [Nat.mul_add] at scaled
  rw [Nat.sub_mul,one_mul]
  have ge : total n j ≤ 2^j*total n j :=
    Nat.le_mul_of_pos_left _ (pow_pos (by decide) j)
  omega

/-- Sum a separate charge for every occurrence of an odd prime square in
a shifted component, with no restriction on shared prime powers. -/
theorem square_events {n j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hj : j≠0) :
    (2^j-1)*(∑s∈n.primeFactors,∑p∈(O n).filter (fun p => p^2 ∣ 1+V n s),(p^2-1)^j)
    ≤ 2^j*row n j 2 + ∑p∈sharedPrimes n,defect n j p := by
  classical
  have cost : (∑s∈n.primeFactors,∑p∈(O n).filter (fun p => p^2 ∣ 1+V n s),(p^2-1)^j) ≤
      total n j := by
    unfold total col
    rw [sum_comm (s:=O n)]
    apply sum_le_sum
    intro s hs
    calc
      _ ≤ ∑p∈(O n).filter (fun p => p^2 ∣ 1+V n s),entry n j s p := by
        apply sum_le_sum
        intro p hp
        obtain ⟨pm,div⟩ := mem_filter.mp hp
        have pp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase pm)
        have exp := (pp.pow_dvd_iff_le_factorization (by omega : 1+V n s≠0)).mp div
        exact Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.pow_le_pow_right pp.pos exp) _) _
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  rw [←accounting hn hj]
  exact (Nat.mul_le_mul_left _ cost).trans (Nat.le_add_right _ _)

#print axioms accounting
#print axioms square_events

/-- The same bound applies to an individual observed square even when
the binary shift itself supplies it. -/
theorem individual {n p s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (odd : p≠2) (hs : s ∈ n.primeFactors) (sq : p^2 ∣ 1+V n s) :
    p^2-1 ≤ row n 1 2 + ∑r∈sharedPrimes n,defect n 1 r := by
  have d : p ∣ 1+V n s := (dvd_pow_self _ (by decide : 2≠0)).trans sq
  have b : ∏t∈n.primeFactors,(1+V n t)=2*n :=
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have totalDiv := d.trans (dvd_prod_of_mem (fun t => 1+V n t) hs)
  rw [b] at totalDiv
  have pn := ((Nat.coprime_primes pp Nat.prime_two).mpr odd).dvd_of_dvd_mul_left totalDiv
  have hp : p ∈ O n := mem_erase.mpr ⟨odd,Nat.mem_primeFactors.mpr ⟨pp,pn,hn.2.ne'⟩⟩
  have exp := (pp.pow_dvd_iff_le_factorization (by omega : 1+V n s≠0)).mp sq
  have term : p^2-1 ≤ entry n 1 s p := by
    simpa only [entry,pow_one,part] using Nat.sub_le_sub_right (Nat.pow_le_pow_right pp.pos exp) 1
  have sr : entry n 1 s p ≤ row n 1 s := single_le_sum (f:=entry n 1 s) (fun _ _ => Nat.zero_le _) hp
  by_cases bin : s=2
  · subst s
    exact (term.trans sr).trans (Nat.le_add_right _ _)
  have h2 := binary hn
  have order : row n 1 s ≤ ∑t∈O n,row n 1 t := single_le_sum (f:=row n 1)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨bin,hs⟩)
  have rowSum : total n 1 = row n 1 2 + ∑t∈O n,row n 1 t := by
    unfold total col
    rw [sum_comm,←add_sum_erase n.primeFactors (fun t => ∑p∈O n,entry n 1 t p) h2]
    rfl
  have eq := accounting hn (show (1:ℕ)≠0 by decide)
  simp only [pow_one,Nat.reduceSub,one_mul] at eq
  omega

#print axioms individual
end SquareAllSources
