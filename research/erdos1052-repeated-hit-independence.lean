import Mathlib

/-! All local hypotheses of the repeated-prime hit problem can hold with arbitrarily many hits.
The required unitary-perfect identity is essential. -/
namespace RepeatedPrimeChainAudit

private theorem nextPrime (p : ℕ) (hp : 0 < p) : ∃ q > p+1, q.Prime ∧ p ∣ q+1 ∧ 5 ∣ q+1 := by
  obtain ⟨q,hq,hpr,hm⟩ := Nat.forall_exists_prime_gt_and_zmodEq (p+1) (q:=5*p) (a:=(-1:ℤ)) (by positivity) (by exact ⟨-1,0,by ring⟩)
  have hd : 5*p ∣ q+1 := by
    apply Int.natCast_dvd_natCast.mp
    simpa using hm.symm.dvd
  exact ⟨q,hq,hpr,(dvd_mul_left p 5).trans hd,(dvd_mul_right 5 p).trans hd⟩

private theorem infinite_chain : ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 5 < f i ∧ (f i).Prime) ∧
    (∀ i, f i ∣ f (i+1)+1 ∧ 5 ∣ f (i+1)+1) := by
  classical
  let next (p : ℕ) := if h : 0<p then (nextPrime p h).choose else 7
  let f (i : ℕ) := Nat.rec (motive := fun _ => ℕ) 7 (fun _ p => next p) i
  have hi (i : ℕ) : 5 < f i ∧ (f i).Prime := by
    induction i with
    | zero => exact ⟨by decide, by decide⟩
    | succ i ih =>
      have pos : 0 < f i := by omega
      have hh := (nextPrime (f i) pos).choose_spec
      change 5 < next (f i) ∧ (next (f i)).Prime
      simpa only [next, dif_pos pos] using And.intro (by omega : 5 < (nextPrime (f i) pos).choose) hh.2.1
  have step (i : ℕ) : f i+1 < f (i+1) ∧ (f (i+1)).Prime ∧ f i ∣ f (i+1)+1 ∧ 5 ∣ f (i+1)+1 := by
    have pos : 0 < f i := lt_trans (by decide) (hi i).1
    simpa [f, next, pos] using (nextPrime (f i) pos).choose_spec
  exact ⟨f,strictMono_nat_of_lt_succ (fun i => by have := (step i).1; omega),hi,fun i => (step i).2.2⟩

private theorem realize (T : Finset ℕ) (v : ℕ → ℕ) (hp : ∀ p ∈ T, p.Prime)
    (hv : ∀ p ∈ T, 0 < v p) : ∃ n : ℕ, n ≠ 0 ∧ n.primeFactors = T ∧
      ∀ p, n.factorization p = if p ∈ T then v p else 0 := by
  classical
  let n := ∏ p ∈ T, p^v p
  have hnon (p : ℕ) (h : p∈T) : p^v p ≠ 0 := pow_ne_zero _ (hp p h).ne_zero
  have hn : n ≠ 0 := (Finset.prod_ne_zero_iff).mpr hnon
  have hv' (p : ℕ) : n.factorization p = if p∈T then v p else 0 := by
    rw [show n=∏ q ∈ T, q^v q from rfl,Nat.factorization_prod_apply hnon]
    calc
      _ = ∑ q ∈ T, (if p=q then v p else 0) := Finset.sum_congr rfl (fun q hq => by
        rw [(hp q hq).factorization_pow, Finsupp.single_apply]; split_ifs <;> grind)
      _ = _ := by classical simp
  refine ⟨n,hn,?_,hv'⟩
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff,hv']
  by_cases hp' : p∈T <;> simp [hp',fun h => (hv p h).ne']

/-- A witness for *every* local premise, with q=r=5, B=2, W=1. These numbers
falsify the conclusion if the unitary-perfect hypothesis is dropped. -/
theorem unbounded_local_hits (A : ℕ) :
  ∃ (n : ℕ) (S P : Finset ℕ) (f : ℕ → ℕ) (k : ℕ),
    (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) ∧ 3∈S ∧ 5∈S ∧
    n.factorization 3 % (2*6) = 6 ∧ S.card = 2 ∧
    P = (n.primeFactors.erase 2).filter (fun p => p∉S) ∧
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p+1)).card ≤ 1 ∧
    (∀ i ≤ k, f i ∈ P) ∧ (∀ i < k, f i ∣ f (i+1)+1) ∧
    2+1 < n.factorization 5 ∧ A < (n.factorization 2).factorization 2 ∧
    A < (n.factorization 5).factorization 2 ∧
    A < ((Finset.range k).filter (fun i => 5 ∣ f (i+1)+1)).card := by
  classical
  obtain ⟨f,mono,pr,edge⟩ := infinite_chain
  let k := A+1
  let P := (Finset.range (k+1)).image f
  let S : Finset ℕ := {3,5}
  let T : Finset ℕ := insert 2 (S ∪ P)
  let v (p : ℕ) := if p=2 ∨ p=5 then 2^(A+2) else if p=3 then 6 else 1
  have plarge (p : ℕ) (hp : p∈P) : 5<p ∧ p.Prime := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact pr i
  have sm (p : ℕ) : p∈S ↔ p=3 ∨ p=5 := by simp [S]
  have tm (p : ℕ) : p∈T ↔ p=2 ∨ p=3 ∨ p=5 ∨ p∈P := by simp [T, sm, or_assoc]
  have good (p : ℕ) (h : p∈T) : p.Prime := by
    rcases (tm p).mp h with rfl|rfl|rfl|h <;> first | decide | exact (plarge p h).2
  have pos (p : ℕ) (_ : p∈T) : 0 < v p := by simp only [v]; split_ifs <;> positivity
  obtain ⟨n,hn,hpf,exp⟩ := realize T v good pos
  have exp2 : n.factorization 2 = 2^(A+2) := by simp [exp,tm,v]
  have exp3 : n.factorization 3 = 6 := by simp [exp,tm,v]
  have exp5 : n.factorization 5 = 2^(A+2) := by simp [exp,tm,v]
  have big : 4 ≤ 2^(A+2) := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 2≤A+2 by omega)
  have Scond (p : ℕ) : p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by
    rw [sm]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨by decide,by decide,(Nat.prime_three.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩
      · exact ⟨by decide,by decide,(Nat.prime_five.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩
    · rintro ⟨hp,h2,hd⟩
      have hl := (hp.pow_dvd_iff_le_factorization hn).mp hd
      by_contra! h
      have : n.factorization p ≤ 1 := by simp [exp,v,h2,h.1,h.2]; split_ifs <;> omega
      omega
  have Pcond : P=(n.primeFactors.erase 2).filter (fun p=>p∉S) := by
    rw [hpf]; ext p; simp only [Finset.mem_filter,Finset.mem_erase,tm,sm]
    exact ⟨fun h => by have := (plarge p h).1; exact ⟨⟨by omega,Or.inr (Or.inr (Or.inr h))⟩,by omega⟩, fun h => by tauto⟩
  have fmem (i : ℕ) (hi : i≤k) : f i ∈ P := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  have leaf : (P.filter (fun p => ∀ c∈P,¬ c∣p+1)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    have only (p : ℕ) (hp : p∈P.filter (fun p => ∀ c∈P, ¬ c∣p+1)) : p=f 0 := by
      obtain ⟨hP,hc⟩ := Finset.mem_filter.mp hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hP
      cases i with
      | zero => rfl
      | succ i => exact False.elim (hc _ (fmem i (by have := Finset.mem_range.mp hi; omega)) (edge i).1)
    exact fun x hx y hy => (only x hx).trans (only y hy).symm
  have I : (Finset.range k).filter (fun i =>5∣f (i+1)+1)=Finset.range k :=
    Finset.filter_eq_self.mpr (fun i _ => (edge i).2)
  refine ⟨n,S,P,f,k,Scond,by decide,by decide,by simp [exp3],by decide,Pcond,leaf,fmem,fun i _ => (edge i).1,?_,?_,?_,?_⟩
  · omega
  · rw [exp2,Nat.factorization_pow_self Nat.prime_two]; omega
  · rw [exp5,Nat.factorization_pow_self Nat.prime_two]; omega
  · simp [I,k]

end RepeatedPrimeChainAudit
