import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Exact auxiliary-prime certificates for the two published ternary
valuation bounds. Each prime has one blocked ordinary prime factor in
its successor, and each blocked factor is used only once per cutoff. -/
namespace ThreeDonorTable
open Finset
structure Entry where
  label : ℕ
  donor : ℕ
  twos : ℕ
  threes : ℕ
  deriving DecidableEq, Repr
def limit (wide:Bool) : ℕ := if wide then 41602 else 10000
def credit (wide:Bool) : ℕ := if wide then 190 else 61
def Valid (X:ℕ) (v:Entry) : Prop :=
  v.label.Prime ∧ 3<v.label ∧ (v.label=5 ∨ v.label%5=4) ∧
  v.donor.Prime ∧ 3<v.donor ∧ v.donor≤X ∧
  v.donor+1 = 2^v.twos * 3^v.threes * v.label

private def primeCheck (p:ℕ) : Bool :=
  decide (2≤p) && (List.range (Nat.sqrt p+1)).all (fun d => decide (2≤d → ¬d∣p))

private theorem checked_prime {p:ℕ} (h:primeCheck p=true) : p.Prime := by
  obtain ⟨hp,hd⟩ := Bool.and_eq_true_iff.mp h
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true hp,?_⟩
  intro d lower upper
  exact (of_decide_eq_true (List.all_eq_true.mp hd d (List.mem_range.mpr (by omega)))) lower

private def checkRow (X:ℕ) (v:Entry) : Bool :=
  (primeCheck v.label && primeCheck v.donor) && decide
    (3<v.label ∧ (v.label=5 ∨ v.label%5=4) ∧ 3<v.donor ∧ v.donor≤X ∧
      v.donor+1=2^v.twos*3^v.threes*v.label)

private theorem checked_row {X:ℕ} {v:Entry} (h:checkRow X v=true) : Valid X v := by
  obtain ⟨pr,eq⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp pr
  obtain ⟨big,blocked,large,bound,fact⟩ := of_decide_eq_true eq
  exact ⟨checked_prime p,big,blocked,checked_prime q,large,bound,fact⟩

private def data10000 : List Entry :=
  [ ⟨5, 9719, 3, 5⟩,
    ⟨19, 683, 2, 2⟩,
    ⟨29, 6263, 3, 3⟩,
    ⟨59, 1061, 1, 2⟩,
    ⟨79, 2843, 2, 2⟩,
    ⟨89, 1601, 1, 2⟩,
    ⟨109, 3923, 2, 2⟩,
    ⟨139, 5003, 2, 2⟩,
    ⟨149, 1787, 2, 1⟩,
    ⟨179, 3221, 1, 2⟩,
    ⟨199, 3581, 1, 2⟩,
    ⟨229, 8243, 2, 2⟩,
    ⟨239, 1433, 1, 1⟩,
    ⟨269, 1613, 1, 1⟩,
    ⟨359, 2153, 1, 1⟩,
    ⟨379, 2273, 1, 1⟩,
    ⟨389, 7001, 1, 2⟩,
    ⟨419, 7541, 1, 2⟩,
    ⟨439, 7901, 1, 2⟩,
    ⟨449, 8081, 1, 2⟩,
    ⟨499, 5987, 2, 1⟩,
    ⟨509, 9161, 1, 2⟩,
    ⟨569, 3413, 1, 1⟩,
    ⟨599, 3593, 1, 1⟩,
    ⟨659, 7907, 2, 1⟩,
    ⟨709, 4253, 1, 1⟩,
    ⟨719, 8627, 2, 1⟩,
    ⟨739, 8867, 2, 1⟩,
    ⟨769, 9227, 2, 1⟩,
    ⟨829, 4973, 1, 1⟩,
    ⟨859, 5153, 1, 1⟩,
    ⟨929, 5573, 1, 1⟩,
    ⟨1009, 6053, 1, 1⟩,
    ⟨1019, 6113, 1, 1⟩,
    ⟨1109, 6653, 1, 1⟩,
    ⟨1279, 7673, 1, 1⟩,
    ⟨1429, 8573, 1, 1⟩,
    ⟨1459, 8753, 1, 1⟩,
    ⟨1489, 8933, 1, 1⟩,
    ⟨1549, 9293, 1, 1⟩,
    ⟨1579, 9473, 1, 1⟩ ]

private def data41602 : List Entry :=
  [ ⟨5, 9719, 3, 5⟩,
    ⟨19, 27701, 1, 6⟩,
    ⟨29, 6263, 3, 3⟩,
    ⟨59, 38231, 3, 4⟩,
    ⟨79, 38393, 1, 5⟩,
    ⟨89, 38447, 4, 3⟩,
    ⟨109, 17657, 1, 4⟩,
    ⟨139, 5003, 2, 2⟩,
    ⟨149, 24137, 1, 4⟩,
    ⟨179, 3221, 1, 2⟩,
    ⟨199, 32237, 1, 4⟩,
    ⟨229, 37097, 1, 4⟩,
    ⟨239, 17207, 3, 2⟩,
    ⟨269, 1613, 1, 1⟩,
    ⟨349, 37691, 2, 3⟩,
    ⟨359, 12923, 2, 2⟩,
    ⟨379, 2273, 1, 1⟩,
    ⟨389, 7001, 1, 2⟩,
    ⟨409, 14723, 2, 2⟩,
    ⟨419, 7541, 1, 2⟩,
    ⟨439, 7901, 1, 2⟩,
    ⟨449, 8081, 1, 2⟩,
    ⟨479, 34487, 3, 2⟩,
    ⟨499, 5987, 2, 1⟩,
    ⟨509, 9161, 1, 2⟩,
    ⟨569, 20483, 2, 2⟩,
    ⟨599, 10781, 1, 2⟩,
    ⟨619, 22283, 2, 2⟩,
    ⟨659, 7907, 2, 1⟩,
    ⟨709, 25523, 2, 2⟩,
    ⟨719, 12941, 1, 2⟩,
    ⟨739, 8867, 2, 1⟩,
    ⟨769, 13841, 1, 2⟩,
    ⟨809, 14561, 1, 2⟩,
    ⟨829, 4973, 1, 1⟩,
    ⟨839, 15101, 1, 2⟩,
    ⟨859, 15461, 1, 2⟩,
    ⟨919, 33083, 2, 2⟩,
    ⟨929, 5573, 1, 1⟩,
    ⟨1009, 6053, 1, 1⟩,
    ⟨1019, 18341, 1, 2⟩,
    ⟨1039, 18701, 1, 2⟩,
    ⟨1109, 19961, 1, 2⟩,
    ⟨1229, 14747, 2, 1⟩,
    ⟨1249, 22481, 1, 2⟩,
    ⟨1259, 15107, 2, 1⟩,
    ⟨1279, 23021, 1, 2⟩,
    ⟨1289, 23201, 1, 2⟩,
    ⟨1319, 23741, 1, 2⟩,
    ⟨1399, 16787, 2, 1⟩,
    ⟨1429, 8573, 1, 1⟩,
    ⟨1459, 26261, 1, 2⟩,
    ⟨1489, 26801, 1, 2⟩,
    ⟨1499, 26981, 1, 2⟩,
    ⟨1549, 9293, 1, 1⟩,
    ⟨1579, 9473, 1, 1⟩,
    ⟨1609, 28961, 1, 2⟩,
    ⟨1619, 19427, 2, 1⟩,
    ⟨1699, 10193, 1, 1⟩,
    ⟨1709, 10253, 1, 1⟩,
    ⟨1759, 21107, 2, 1⟩,
    ⟨1789, 10733, 1, 1⟩,
    ⟨1879, 11273, 1, 1⟩,
    ⟨1949, 35081, 1, 2⟩,
    ⟨1979, 23747, 2, 1⟩,
    ⟨2069, 12413, 1, 1⟩,
    ⟨2099, 37781, 1, 2⟩,
    ⟨2129, 38321, 1, 2⟩,
    ⟨2269, 40841, 1, 2⟩,
    ⟨2339, 14033, 1, 1⟩,
    ⟨2459, 14753, 1, 1⟩,
    ⟨2539, 15233, 1, 1⟩,
    ⟨2579, 15473, 1, 1⟩,
    ⟨2609, 31307, 2, 1⟩,
    ⟨2659, 31907, 2, 1⟩,
    ⟨2699, 16193, 1, 1⟩,
    ⟨2749, 16493, 1, 1⟩,
    ⟨2819, 33827, 2, 1⟩,
    ⟨2939, 35267, 2, 1⟩,
    ⟨3049, 36587, 2, 1⟩,
    ⟨3079, 36947, 2, 1⟩,
    ⟨3109, 37307, 2, 1⟩,
    ⟨3119, 18713, 1, 1⟩,
    ⟨3169, 19013, 1, 1⟩,
    ⟨3229, 19373, 1, 1⟩,
    ⟨3259, 19553, 1, 1⟩,
    ⟨3299, 19793, 1, 1⟩,
    ⟨3319, 19913, 1, 1⟩,
    ⟨3329, 19973, 1, 1⟩,
    ⟨3389, 20333, 1, 1⟩,
    ⟨3449, 20693, 1, 1⟩,
    ⟨3739, 22433, 1, 1⟩,
    ⟨3769, 22613, 1, 1⟩,
    ⟨3889, 23333, 1, 1⟩,
    ⟨4019, 24113, 1, 1⟩,
    ⟨4079, 24473, 1, 1⟩,
    ⟨4099, 24593, 1, 1⟩,
    ⟨4159, 24953, 1, 1⟩,
    ⟨4229, 25373, 1, 1⟩,
    ⟨4289, 25733, 1, 1⟩,
    ⟨4649, 27893, 1, 1⟩,
    ⟨4799, 28793, 1, 1⟩,
    ⟨4889, 29333, 1, 1⟩,
    ⟨4909, 29453, 1, 1⟩,
    ⟨5099, 30593, 1, 1⟩,
    ⟨5119, 30713, 1, 1⟩,
    ⟨5209, 31253, 1, 1⟩,
    ⟨5449, 32693, 1, 1⟩,
    ⟨5519, 33113, 1, 1⟩,
    ⟨5569, 33413, 1, 1⟩,
    ⟨5779, 34673, 1, 1⟩,
    ⟨6079, 36473, 1, 1⟩,
    ⟨6359, 38153, 1, 1⟩,
    ⟨6379, 38273, 1, 1⟩,
    ⟨6389, 38333, 1, 1⟩,
    ⟨6449, 38693, 1, 1⟩,
    ⟨6659, 39953, 1, 1⟩,
    ⟨6709, 40253, 1, 1⟩,
    ⟨6829, 40973, 1, 1⟩,
    ⟨6869, 41213, 1, 1⟩ ]

private def entries (wide:Bool) := if wide then data41602 else data10000
def rows (wide:Bool) : Finset Entry := (entries wide).toFinset
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem raw (wide:Bool) :
    (entries wide).all (checkRow (limit wide)) = true ∧
    ((entries wide).map Entry.label).Nodup ∧
    ((entries wide).map Entry.donor).Nodup ∧
    ((entries wide).map Entry.threes).sum = credit wide := by
  cases wide <;> decide +kernel

theorem verified (wide:Bool) :
    (∀ v∈rows wide, Valid (limit wide) v) ∧
    (∀ v∈rows wide, ∀ u∈rows wide, v.label=u.label → v=u) ∧
    (∀ v∈rows wide, ∀ u∈rows wide, v.donor=u.donor → v=u) ∧
    (∑ v∈rows wide, v.threes)=credit wide := by
  obtain ⟨v,l,d,s⟩ := raw wide
  refine ⟨fun x hx => checked_row (List.all_eq_true.mp v _ (List.mem_toFinset.mp hx)), ?_, ?_, ?_⟩
  · intro x hx y hy eq
    exact List.inj_on_of_nodup_map l (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) eq
  · intro x hx y hy eq
    exact List.inj_on_of_nodup_map d (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) eq
  · exact (List.sum_toFinset Entry.threes (List.Nodup.of_map Entry.label l)).trans s

#print axioms verified
end ThreeDonorTable

/- Supplement the primes in the physical support by disjoint auxiliary
primes before using @rodolfoquint's two certified valuation bounds.
The successor of each auxiliary prime has its own blocked prime label. -/
namespace ThreeVirtualBudget
open Finset ThreeDonorTable

def ordinary (n:ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter fun p => p ∉ ({3}:Finset ℕ)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
  (kernel_balance_three)

private theorem marked {X:ℕ} {v:Entry} (hv:Valid X v) {q:ℕ}
    (pr:q.Prime) (big:3<q) (dvd:q∣v.donor+1) : q=v.label := by
  rw [hv.2.2.2.2.2.2] at dvd
  rcases pr.dvd_mul.mp dvd with left|right
  · rcases pr.dvd_mul.mp left with two|three
    · have h := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow two)
      omega
    · have h := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow three)
      omega
  · exact (Nat.prime_dvd_prime_iff_eq pr hv.1).mp right

theorem available (wide:Bool) {P:Finset ℕ}
    (pr:∀p∈P,p.Prime ∧ p≠2 ∧ p≠3 ∧ p≤limit wide)
    (unique:∀q,q.Prime → 3<q → ∀p∈P,∀r∈P,q∣p+1 → q∣r+1 → p=r)
    (blocked:∀q,q.Prime → 3<q → (q=5 ∨ q%5=4) → ∀p∈P,¬q∣p+1) :
    ∑ p ∈ P,(p+1).factorization 3 ≤ (if wide then 610 else 242) := by
  obtain ⟨valid,labels,donors,credits⟩ := verified wide
  let V := (rows wide).image Entry.donor
  have tagdiv (v:Entry) (hv:v∈rows wide) : v.label ∣ v.donor+1 := by
    rw [(valid v hv).2.2.2.2.2.2]; exact dvd_mul_left _ _
  have tagblocked (v:Entry) (hv:v∈rows wide) (p:ℕ) (hp:p∈P) : ¬v.label∣p+1 :=
    blocked _ (valid v hv).1 (valid v hv).2.1 (valid v hv).2.2.1 p hp
  have dis : Disjoint P V := by
    apply Finset.disjoint_left.mpr
    intro p hp hv
    obtain ⟨v,member,rfl⟩ := mem_image.mp hv
    exact tagblocked v member _ hp (tagdiv v member)
  have physical (p) (hp:p∈P∪V) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p≤limit wide := by
    rcases mem_union.mp hp with h|h
    · exact pr _ h
    obtain ⟨v,vh,rfl⟩ := mem_image.mp h
    have ok := valid v vh
    have large := ok.2.2.2.2.1
    exact ⟨ok.2.2.2.1,by omega,by omega,ok.2.2.2.2.2.1⟩
  have unique' (q) (qp:q.Prime) (big:3<q) (p) (pm:p∈P∪V) (r) (rm:r∈P∪V)
      (pd:q∣p+1) (rd:q∣r+1) : p=r := by
    rcases mem_union.mp pm with p0|p1 <;> rcases mem_union.mp rm with r0|r1
    · exact unique q qp big p p0 r r0 pd rd
    · obtain ⟨v,vh,rfl⟩ := mem_image.mp r1
      exact (tagblocked v vh p p0 ((marked (valid v vh) qp big rd) ▸ pd)).elim
    · obtain ⟨v,vh,rfl⟩ := mem_image.mp p1
      exact (tagblocked v vh r r0 ((marked (valid v vh) qp big pd) ▸ rd)).elim
    · obtain ⟨v,vh,rfl⟩ := mem_image.mp p1
      obtain ⟨u,uh,rfl⟩ := mem_image.mp r1
      have lbl := (marked (valid v vh) qp big pd).symm.trans (marked (valid u uh) qp big rd)
      exact congrArg Entry.donor (labels v vh u uh lbl)
  have sumcred : credit wide ≤ ∑ t∈V,(t+1).factorization 3 := by
    rw [←credits]
    dsimp only [V]
    rw [sum_image (show Set.InjOn Entry.donor (↑(rows wide)) from
      fun v vh u uh => donors v vh u uh)]
    apply sum_le_sum
    intro v vh
    apply (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : v.donor+1≠0)).mp
    rw [(valid v vh).2.2.2.2.2.2]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  cases wide
  · have bound := OddThreeDonors.low_budget (P∪V) physical unique'
    rw [sum_union dis] at bound
    change 61 ≤ _ at sumcred
    change _ ≤ 242
    omega
  · have bound := OddThreeDonors.wide_budget (P∪V) physical unique'
    rw [sum_union dis] at bound
    change 190 ≤ _ at sumcred
    change _ ≤ 610
    omega

theorem donor_bounds {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (single:∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he:n.factorization 3%4=2)
    (wide:Bool) :
    ∑ p ∈ (ordinary n).filter (fun p => p≤limit wide), (p+1).factorization 3 ≤
      (if wide then 610 else 242) := by
  obtain ⟨ps,eq⟩ := kernel_balance_three hn single
  obtain ⟨incl,_,unique,_,_,_,_,busy⟩ :=
    facts ps (prime_dvd_prime_pow (z:=3) (e:=n.factorization 3) (by decide)) eq
  have fived : 5∣1+3^(n.factorization 3) :=
    (show 5∣1+3^2 by decide).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
        (e0:=2) he)
  have ban5 := busy 5 (by decide) (by decide) (by decide) fived
  apply available
  · intro p h
    obtain ⟨pm,lim⟩ := mem_filter.mp h
    exact ⟨(ps p pm).1,(ps p pm).2,by simpa only [mem_singleton] using (mem_filter.mp pm).2,lim⟩
  · intro q qp big p hp r hr pd rd
    exact unique q qp (by omega) (by simp only [mem_singleton]; omega)
      p (mem_filter.mp hp).1 r (mem_filter.mp hr).1 pd rd
  · intro q qp big blocked p hp pd
    rcases blocked with rfl|res
    · exact ban5 p (mem_filter.mp hp).1 pd
    have here := incl q qp (by omega) (by simp only [mem_singleton]; omega)
      p (mem_filter.mp hp).1 pd
    exact ban5 q here (Nat.dvd_of_mod_eq_zero (by omega))

#print axioms available
#print axioms donor_bounds

private theorem even_seed {a:ℕ} (even:Even a) : (2^a+1).factorization 3 = 0 := by
  obtain ⟨b,hb⟩ := even
  have eq : 2^a = 4^b := by rw [hb,show b+b=2*b by omega,pow_mul]; rfl
  have m : 4^b%3=1 := by rw [Nat.pow_mod,show 4%3=1 by decide,one_pow]; decide
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [eq,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,m]
  decide

private theorem seed_cap {a:ℕ} (mod18:a%18≠9) :
    (2^a+1).factorization 3 ≤ 2 := by
  by_cases ho : Odd a
  · rw [Erdos1052OddThreeArithmetic.seed_factorization_three ho]
    have low : a.factorization 3 < 2 := by
      by_contra! high
      have dvd := (Nat.prime_three.pow_dvd_iff_le_factorization ho.pos.ne').mpr high
      have dm : 9 ∣ a := by norm_num at dvd ⊢; exact dvd
      have od := Nat.odd_iff.mp ho
      omega
    omega
  · rw [even_seed (Nat.not_odd_iff_even.mp ho)]
    decide

theorem outside_budget {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (single:∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he:n.factorization 3%4=2)
    (wide:Bool) : n.factorization 3 ≤ (2^(padicValNat 2 n)+1).factorization 3 +
      (if wide then 610 else 242) +
      ∑ p ∈ (ordinary n).filter (fun p => limit wide < p), (p+1).factorization 3 := by
  obtain ⟨ps,eq⟩ := kernel_balance_three hn single
  have props (p) (hp:p∈ordinary n) : p.Prime ∧ p≠2 ∧ p≠3 :=
    ⟨(ps p hp).1,(ps p hp).2,by simpa only [mem_singleton] using (mem_filter.mp hp).2⟩
  have charge := Erdos1052OddThreeBudget.normalized_three_charge props eq
  have low := donor_bounds hn single he wide
  have parts := Finset.sum_filter_add_sum_filter_not (ordinary n) (fun p => p≤limit wide)
    (fun p => (p+1).factorization 3)
  simp only [not_le] at parts
  cases wide <;> simp only [Bool.false_eq_true,reduceIte] at low ⊢ <;> omega

theorem large_donors {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (single:∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he:n.factorization 3%4=2)
    (large:800<n.factorization 3) (mod18:padicValNat 2 n%18≠9) (wide:Bool) :
    (if wide then 190 else 558) ≤
      ∑ p ∈ (ordinary n).filter (fun p => limit wide < p), (p+1).factorization 3 := by
  have h := outside_budget hn single he wide
  have cap := seed_cap mod18
  cases wide <;> simp only [Bool.false_eq_true,reduceIte] at h ⊢ <;> omega

theorem even_large_donors {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (single:∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he:n.factorization 3%4=2)
    (large:800<n.factorization 3) (ha:Even (padicValNat 2 n)) (wide:Bool) :
    (if wide then 192 else 560) ≤
      ∑ p ∈ (ordinary n).filter (fun p => limit wide < p), (p+1).factorization 3 := by
  have h := outside_budget hn single he wide
  rw [even_seed ha] at h
  cases wide <;> simp only [Bool.false_eq_true,reduceIte] at h ⊢ <;> omega

#print axioms large_donors
#print axioms even_large_donors
end ThreeVirtualBudget
