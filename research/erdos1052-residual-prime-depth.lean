import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Residual factors of the complementary product from reduction 59375.
Its unmarked_quotient theorem, based on descent of the binary seed and
lifting the exponent, identifies each residual as a product of full prime
powers. Comparing the two seed sizes leaves exactly the primes in D. -/

namespace ResidualProduct
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1
  (unmarked_quotient square_in_seed)
def G (a : ℕ) := a.primeFactors.filter (fun p=>p%3=2 ∧ p∣2^a+1)
def retained (a : ℕ) := a.primeFactors \ G a
def M (a : ℕ) := ∏p∈retained a,p^a.factorization p
def D (a : ℕ) := (retained a).filter (fun q=>q∣2^a+1 ∧ ¬q∣2^(M a)+1)
def removedPart (a : ℕ) := ∏p∈G a,p^a.factorization p

theorem positive (a : ℕ) : 0<M a :=
  prod_pos fun _ hq=>pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1).pos _
theorem decompose {a : ℕ} (ha : 0<a) : a=M a*removedPart a :=
  (Nat.prod_primeFactors_pow_factorization ha.ne').trans (prod_sdiff (filter_subset _ _)).symm
theorem removed_odd {a : ℕ} (ha : 0<a) : Odd (removedPart a) :=
  prod_induction _ Odd (fun _ _=>Odd.mul) odd_one (fun _ hq=>
    (((even_two.pow_of_ne_zero ha.ne').add_odd odd_one).of_dvd_nat (mem_filter.mp hq).2.2).pow)
theorem seed_dvd {a:ℕ} (ha:0<a) : 2^(M a)+1∣2^a+1 := by
  conv_rhs => rw [decompose ha,pow_mul]
  simpa only [one_pow] using (removed_odd ha).nat_add_dvd_pow_add_pow (2^(M a)) 1

theorem multiplicity (a p : ℕ) : (M a).factorization p = if p∈retained a then a.factorization p else 0 := by
  rw [M,Nat.factorization_prod_apply (S:=retained a) (g:=fun q=>q^a.factorization q) (p:=p) (fun q hq=>pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1).ne_zero)]
  calc
    _ = ∑q∈retained a,if q=p then a.factorization p else 0 := by
      apply sum_congr rfl
      intro q hq
      have qp:=Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
      rw [qp.factorization_pow,Finsupp.single_apply]
      by_cases eq : q=p <;> simp only [eq,if_true,if_false]
    _ = _ := by simp

theorem prime_set (a : ℕ) : (M a).primeFactors=retained a := by
  ext p
  rw [←Nat.support_factorization,Finsupp.mem_support_iff,multiplicity]
  by_cases hp:p∈retained a
  · simp only [hp,if_true,iff_true]
    exact Finsupp.mem_support_iff.mp (mem_sdiff.mp hp).1
  · simp [hp]

theorem residual {a : ℕ} (ha : 0<a) :
    M a / Nat.gcd (M a) (2^(M a)+1) =
      (a/Nat.gcd a (2^a+1)) * ∏q∈D a,q^a.factorization q := by
  let T:=a.primeFactors \ (a.primeFactors.filter (fun q=>q∣2^a+1))
  let H:=(M a).primeFactors \ ((M a).primeFactors.filter (fun q=>q∣2^(M a)+1))
  have sets : H=T∪D a := by
    ext q
    have keep (d:q∣2^(M a)+1) : q∣2^a+1 := d.trans (seed_dvd ha)
    simp only [H,T,prime_set,D,retained,G,mem_union,mem_sdiff,mem_filter]
    tauto
  have dis : Disjoint T (D a) := by
    apply disjoint_left.mpr
    intro q ht hd
    obtain ⟨ha',out⟩:=mem_sdiff.mp ht
    exact out (mem_filter.mpr ⟨ha',(mem_filter.mp hd).2.1⟩)
  have source : T∪D a⊆retained a := by rw [←sets,←prime_set]; exact sdiff_subset
  calc
    _ = ∏q∈H,q^(M a).factorization q := (unmarked_quotient (positive a)).symm
    _ = ∏q∈T∪D a,q^a.factorization q := by
      rw [sets]
      exact prod_congr rfl (fun q hq=>by rw [multiplicity,if_pos (source hq)])
    _ = _ := by rw [prod_union dis,←unmarked_quotient ha]

theorem shared_subset {n a : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (shape : padicValNat 2 n=a) (ha : 0<a) :
    G a ∪ D a ⊆ S := by
  have two : 2∣n := dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
  have ht := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,hn.2.ne'⟩
  have seed : 2^a+1∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa only [Nat.factorization_def n Nat.prime_two,shape,add_comm 1] using
      (dvd_prod_of_mem (fun q:ℕ=>1+q^n.factorization q) ht)
  intro q hq
  have both : q∈a.primeFactors ∧ q∣2^a+1 := by
    rcases mem_union.mp hq with g|d
    · exact ⟨(mem_filter.mp g).1,(mem_filter.mp g).2.2⟩
    · exact ⟨(mem_sdiff.mp (mem_filter.mp d).1).1,(mem_filter.mp d).2.1⟩
  have qp:=Nat.prime_of_mem_primeFactors both.1
  have qo:=((even_two.pow_of_ne_zero ha.ne').add_odd odd_one).of_dvd_nat both.2
  have sq:=(square_in_seed ha qp qo (Nat.dvd_of_mem_primeFactors both.1) both.2).trans seed
  exact (hs q).mpr ⟨qp,fun eq=>(by decide : ¬Odd 2) (eq ▸ qo),
    ((Nat.coprime_two_right.mpr qo).pow_left 2).dvd_of_dvd_mul_left sq⟩

end ResidualProduct
#print axioms ResidualProduct.residual
#print axioms ResidualProduct.shared_subset

/- The multiplicative-order obstruction for deletion of odd prime powers from
an exponent a congruent to 64 modulo 128. A prime lost on deletion detects a
specific deleted prime in its order. The first power-of-two bound and its
quadratic-residue improvement follow from the order of a 2-power root of -1. -/
namespace ResidualOrder
theorem period {p m : ℕ} (pp : p.Prime) (om : Odd m) (seed : p∣2^(64*m)+1) :
    let e := orderOf (-((2:ZMod p)^64))
    e∣m ∧ 256*e∣p-1 := by
  intro e
  have ge := pp.two_le
  have tw : 2∣2^(64*m) := dvd_pow_self 2 (by have := om.pos; omega)
  have gt : 2 < p := by
    by_contra! tiny
    have z : p=2 := by omega
    rw [z] at seed
    omega
  let _ : Fact p.Prime := ⟨pp⟩
  have neg : (-1:ZMod p) ≠ 1 := by
    intro h
    have zero : (2:ZMod p)=0 := by linear_combination -h
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
    exact (Nat.not_le.mpr gt) (Nat.le_of_dvd (by decide) dv)
  have hseed := (ZMod.natCast_eq_zero_iff (2^(64*m)+1) p).mpr seed
  push_cast at hseed
  have binary : (2:ZMod p)^(64*m) = -1 := eq_neg_of_add_eq_zero_left hseed
  have half : ((2:ZMod p)^m)^(2^6) = -1 := by
    simpa only [←pow_mul,show (2:ℕ)^6=64 by decide,Nat.mul_comm m 64] using binary
  have ord2 : orderOf ((2:ZMod p)^m)=2^(6+1) := orderOf_eq_prime_pow (p:=2) (n:=6)
    (by rw [half]; exact neg) (by rw [pow_succ,pow_mul,half]; norm_num)
  have nz : (2:ZMod p)^m≠0 := by
    intro zero
    rw [zero,zero_pow (by decide)] at half
    exact one_ne_zero (neg_eq_zero.mp half.symm)
  have h128 := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord2] at h128
  change 128∣p-1 at h128
  have root : (-((2:ZMod p)^64))^m=1 := by rw [om.neg_pow,←pow_mul,binary,neg_neg]
  have oddOrder : e∣m := orderOf_dvd_of_pow_eq_one root
  have odd := om.of_dvd_nat oddOrder
  have unit : -((2:ZMod p)^64)≠0 := by
    intro zero
    rw [zero,zero_pow om.pos.ne'] at root
    exact zero_ne_one root
  have ed : e∣p-1 := ZMod.orderOf_dvd_card_sub_one unit
  obtain ⟨y,hy⟩ := (ZMod.exists_sq_eq_two_iff (by omega : p≠2)).mpr (Or.inl (by omega))
  rw [←pow_two] at hy
  have stage : (y^m)^(2^7) = -1 :=
    calc
      _ = (y^2)^(64*m) := by rw [←pow_mul,←pow_mul]; congr 1; ring
      _ = _ := by rw [←hy]; exact binary
  have main : orderOf (y^m)=2^(7+1) := orderOf_eq_prime_pow (p:=2) (n:=7)
    (by rw [stage]; exact neg) (by rw [pow_succ,pow_mul,stage]; norm_num)
  have yu : y^m≠0 := by
    intro zero
    rw [zero,zero_pow (by decide)] at stage
    exact one_ne_zero (neg_eq_zero.mp stage.symm)
  have d256 := ZMod.orderOf_dvd_card_sub_one yu
  rw [main] at d256
  change 256∣p-1 at d256
  have cop : Nat.Coprime 256 e := odd.coprime_two_left.pow_left 8
  exact ⟨oddOrder,cop.mul_dvd_of_dvd_of_dvd d256 ed⟩


theorem lost_order {u c q : ℕ} (ou : Odd u) (oc : Odd c) (qp : q.Prime)
    (hit : q∣2^(64*(u*c))+1) (lost : ¬q∣2^(64*u)+1) :
    ∃p : ℕ, p.Prime ∧ p∣c ∧ p∣orderOf (-((2:ZMod q)^64)) ∧ 256*p∣q-1 := by
  let x := -((2:ZMod q)^64)
  let e := orderOf x
  obtain ⟨div,full⟩ := period qp (ou.mul oc) hit
  change e∣u*c at div
  change 256*e∣q-1 at full
  have no : ¬e∣u := by
    rintro ⟨j,ej⟩
    have z : x^u=1 := by rw [ej,pow_mul,pow_orderOf_eq_one,one_pow]
    change (-((2:ZMod q)^64))^u=1 at z
    rw [ou.neg_pow,←pow_mul] at z
    apply lost
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    push_cast
    linear_combination -z
  have bad : ¬ e.Coprime c := fun cop => no (cop.dvd_of_dvd_mul_right div)
  obtain ⟨p,pp,pe,pc⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  exact ⟨p,pp,pc,pe,(Nat.mul_dvd_mul_left 256 pe).trans full⟩

set_option maxRecDepth 6000 in
theorem inert_floor {u p : ℕ} (ou : Odd u) (pp : p.Prime) (pr : p%3=2)
    (seed : p∣2^(64*u)+1) : 3329≤p := by
  obtain ⟨_,per⟩ := period pp ou seed
  obtain ⟨k,hk⟩ := (dvd_mul_right 256 _).trans per
  have shape : p=256*k+1 := by have := pp.two_le; omega
  by_contra! small
  have fin : k<13 := by omega
  have cert : ∀i : Fin 13,(256*i.val+1).Prime → (256*i.val+1)%3=2 → 256*i.val+1=257 := by decide +kernel
  have e : p=257 := by rw [shape] at pp pr ⊢; exact cert ⟨k,fin⟩ pp pr
  rw [e] at seed
  have root := (ZMod.natCast_eq_zero_iff _ 257).mpr seed
  rw [pow_mul] at root
  push_cast at root
  rw [show (18446744073709551616:ZMod 257)=1 by decide +kernel,one_pow] at root
  exact (by decide : (1:ZMod 257)+1≠0) root

end ResidualOrder
#print axioms ResidualOrder.lost_order
#print axioms ResidualOrder.inert_floor

/- Deleting shared prime powers of residue two can remove divisibility of the
binary component at a different prime q. The exact order modulo q must contain
a deleted prime, and the residue classes strengthen the spacing to 768p. -/

namespace ResidualEdges
open Finset ResidualProduct

theorem shape {a : ℕ} (ha : a%128=64) :
    ∃u : ℕ, Odd u ∧ M a=64*u ∧ a=64*(u*removedPart a) := by
  have pos : 0<a := by omega
  have cut := decompose pos
  have oc := removed_odd pos
  have cop : Nat.Coprime 64 (removedPart a) := oc.coprime_two_left.pow_left 6
  have dvd : 64∣M a := cop.dvd_of_dvd_mul_right (cut ▸ (show 64∣a by omega))
  obtain ⟨u,mu⟩ := dvd
  have full : a=64*(u*removedPart a) := cut.trans (by rw [mu,Nat.mul_assoc])
  have ouc : Odd (u*removedPart a) := Nat.odd_iff.mpr (by
    have eq := congrArg (fun i:ℕ=>i%128) full
    change a%128=(64*(u*removedPart a))%128 at eq
    omega)
  exact ⟨u,(Nat.odd_mul.mp ouc).1,mu,full⟩

theorem lost {a q : ℕ} (ha : a%128=64) (hq : q∈D a) :
    q.Prime ∧ q%3=1 ∧ 2556673≤q ∧
    ∃p∈G a, 3329≤p ∧ p∣orderOf (-((2:ZMod q)^64)) ∧ 768*p∣q-1 := by
  have pos : 0<a := by omega
  obtain ⟨u,ou,mu,eq⟩ := shape ha
  obtain ⟨mem,yes,no⟩ := mem_filter.mp hq
  obtain ⟨qa,ng⟩ := mem_sdiff.mp mem
  have qp := Nat.prime_of_mem_primeFactors qa
  have qr2 : q%3≠2 := fun r => ng (mem_filter.mpr ⟨qa,r,yes⟩)
  have no3 : ¬3∣2^a+1 := by
    intro dv
    have z := (ZMod.natCast_eq_zero_iff _ 3).mpr dv
    have even : Even a := even_iff_two_dvd.mpr (by omega)
    push_cast at z
    rw [show (2:ZMod 3) = -1 by decide,even.neg_one_pow] at z
    exact (by decide : (1:ZMod 3)+1≠0) z
  have qr0 : q%3≠0 := fun r => no3 ((Nat.dvd_of_mod_eq_zero r).trans yes)
  have qr : q%3=1 := by omega
  have oc := removed_odd pos
  have yes' : q∣2^(64*(u*removedPart a))+1 := by simpa only [←eq] using yes
  have no' : ¬q∣2^(64*u)+1 := by simpa only [←mu] using no
  obtain ⟨p,pp,pc,po,div⟩ := ResidualOrder.lost_order ou oc qp yes' no'
  obtain ⟨t,tg,power⟩ := (pp.prime.dvd_finsetProd_iff (fun t => t^a.factorization t)).mp pc
  have tp := Nat.prime_of_mem_primeFactors (mem_filter.mp tg).1
  have pt := (Nat.prime_dvd_prime_iff_eq pp tp).mp (pp.dvd_of_dvd_pow power)
  have pg : p∈G a := pt ▸ tg
  obtain ⟨_,pr,ps⟩ := mem_filter.mp pg
  have lb := ResidualOrder.inert_floor (ou.mul oc) pp pr (by simpa only [←eq] using ps)
  have cop : Nat.Coprime 3 (256*p) := Nat.coprime_mul_iff_right.mpr ⟨by decide,
    Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)⟩
  have whole := cop.mul_dvd_of_dvd_of_dvd (show 3∣q-1 by have := qp.two_le; omega) div
  rw [←Nat.mul_assoc] at whole
  change 768*p∣q-1 at whole
  have size := Nat.le_of_dvd (show 0<q-1 by have := qp.two_le; omega) whole
  exact ⟨qp,qr,by omega,p,pg,lb,po,whole⟩

end ResidualEdges
#print axioms ResidualEdges.lost

/- @strantalis established the 518 bound from a fixed Euler factor in
3114c9ad47 (private card_cap in the grandparent reduction). We record that
bound with just its needed hypotheses. Neither possible fixed prime belongs
to the two classes G and D, which reserves an additional place. -/

namespace ResidualSupportCap
open Finset ResidualProduct

theorem cap {S : Finset ℕ} (dom : ∀q∈S,S.card+3≤q)
    (adm : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (anchor : 274177∈S ∨ 137089∈S) : S.card≤518 := by
  let w (q:ℕ) := ((q:ℚ)+1)/((q:ℚ)-2-S.card)
  have den (q:ℕ) (hq:q∈S) : 0<(q:ℚ)-2-S.card := by
    have hl : (S.card:ℚ)+3≤q := by exact_mod_cast dom q hq
    linarith
  have one (q:ℕ) (hq:q∈S) : 1≤w q := by
    apply (le_div_iff₀ (den q hq)).mpr
    have : (0:ℚ)≤S.card := by positivity
    linarith
  have term (p:ℕ) (inS:p∈S) (ub:p≤274177) : S.card≤518 := by
    have pv : w p ≤ 2101/2097 := calc
      _ ≤ ∏q∈S,w q := by
        rw [←Finset.mul_prod_erase S w inS]
        exact le_mul_of_one_le_right (zero_le_one.trans (one p inS))
          (Finset.one_le_prod fun q hq=>one q (mem_of_mem_erase hq))
      _ ≤ _ := adm
    have eq := (div_le_iff₀ (den p inS)).mp pv
    have upper : (p:ℚ)≤274177 := by exact_mod_cast ub
    by_contra! bad
    have lower : (519:ℚ)≤S.card := by exact_mod_cast (show 519≤S.card by omega)
    linarith
  exact anchor.elim (fun h=>term _ h (by decide)) (fun h=>term _ h (by decide))

private theorem lower_in_seed {a:ℕ} (res : a%128=64) : 274177∣2^(M a)+1 := by
  have ha : 0<a := by omega
  have odd:=removed_odd ha
  have cop : Nat.Coprime 64 (removedPart a) := odd.coprime_two_left.pow_left 6
  have full : 64∣M a*removedPart a := by rw [←decompose ha]; omega
  obtain ⟨k,mk⟩:=cop.dvd_of_dvd_mul_right full
  have no : ¬128∣M a := by
    intro d
    exact (by omega : ¬128∣a) (by rw [decompose ha]; exact d.trans (dvd_mul_right _ _))
  have ok : Odd k := Nat.odd_iff.mpr (by omega)
  rw [mk,pow_mul]
  exact (by decide : 274177∣2^64+1).trans (by simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (2^64) 1)

private theorem middle_off {a:ℕ} (res : a%128=64) : ¬137089∣2^a+1 := by
  obtain ⟨k,mk⟩ : 64∣a := by omega
  have baseNat : 2^(64*1071)≡1 [MOD 137089] := by decide +kernel
  have base : (2:ZMod 137089)^(64*1071)=1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr baseNat
  intro div
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at zero
  have z : (2:ZMod 137089)^(64*k) = -1 := by rw [←mk]; exact eq_neg_of_add_eq_zero_left zero
  have bad : (-1:ZMod 137089)=1 := calc
    _ = (-1:ZMod 137089)^1071 := by rw [(by decide : Odd 1071).neg_pow,one_pow]
    _ = ((2:ZMod 137089)^(64*k))^1071 := by rw [z]
    _ = ((2:ZMod 137089)^(64*1071))^k := by rw [←pow_mul,←pow_mul,Nat.mul_right_comm 64 k 1071]
    _ = 1 := by rw [base,one_pow]
  exact (by decide : (-1:ZMod 137089)≠1) bad

theorem count {n a : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (shape : padicValNat 2 n=a) (res : a%128=64)
    (dom : ∀q∈S,S.card+3≤q) (adm : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (anchor : 274177∈S ∨ 137089∈S) : (G a).card+(D a).card+1≤S.card ∧ S.card≤518 := by
  have dis : Disjoint (G a) (D a) := disjoint_left.mpr (fun q qg qd=>(mem_sdiff.mp (mem_filter.mp qd).1).2 qg)
  have sub:=shared_subset hn hs shape (by omega : 0<a)
  have reserve (q:ℕ) (inS:q∈S) (outG:q∉G a) (outD:q∉D a) : (G a).card+(D a).card+1≤S.card := by
    have out : q∉G a∪D a := fun m=>(mem_union.mp m).elim outG outD
    have le:=card_le_card (insert_subset inS sub)
    rwa [card_insert_of_notMem out,card_union_of_disjoint dis] at le
  refine ⟨?_,cap dom adm anchor⟩
  rcases anchor with h|h
  · exact reserve _ h (fun m=>(by decide : ¬274177%3=2) (mem_filter.mp m).2.1)
      (fun m=>(mem_filter.mp m).2.2 (lower_in_seed res))
  · exact reserve _ h (fun m=>(by decide : ¬137089%3=2) (mem_filter.mp m).2.1)
      (fun m=>middle_off res (mem_filter.mp m).2.1)

end ResidualSupportCap
#print axioms ResidualSupportCap.cap
#print axioms ResidualSupportCap.count

/- A small self-contained version of @AlfredMelson's fresh-prime argument
(349fbeca3b) and @strantalis's new_prime (3114c9ad47). Lifting the exponent
at each old prime directly excludes it from the new complementary block. -/

namespace ResidualFresh
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

private theorem fresh {x t:ℕ} (two : 2∣x) (rx:x%3=1) (tp:t.Prime)
    (ot:Odd t) (rt:t%3=2) (tx:t∣x+1) :
    ∃q:ℕ,q.Prime ∧ q%3=2 ∧ q∣x^t+1 ∧ ¬q∣x+1 := by
  obtain ⟨R,de⟩ : x+1∣x^t+1 := by simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow x 1
  have rn : R≠0 := by intro h; rw [h,mul_zero] at de; omega
  have val (p : ℕ) (pp:p.Prime) (old:p∣x+1) : R.factorization p=t.factorization p := by
    let _ : Fact p.Prime := ⟨pp⟩
    have op:=pp.odd_of_ne_two (by rintro rfl; omega)
    have no : ¬p∣x := fun d=>pp.not_dvd_one ((Nat.dvd_add_right d).mp old)
    have eq:=padicValNat.pow_add_pow (x:=x) (y:=1) op old no (n:=t) ot
    rw [one_pow,de,padicValNat.mul (by omega : x+1≠0) rn] at eq
    rw [Nat.factorization_def _ pp,Nat.factorization_def _ pp]
    omega
  have vr := val t tp tx
  rw [tp.factorization_self] at vr
  obtain ⟨c,rc⟩:= (tp.dvd_iff_one_le_factorization rn).mpr vr.ge
  have cn : c≠0 := by intro z; rw [z,mul_zero] at rc; exact rn rc
  have tc : ¬t∣c := by
    intro d
    have le := (tp.dvd_iff_one_le_factorization cn).mp d
    rw [rc,Nat.factorization_mul tp.ne_zero cn,Finsupp.add_apply,tp.factorization_self] at vr
    omega
  have pr : x^t%3=1 := by rw [Nat.pow_mod,rx,one_pow]; decide
  have rr := congrArg (fun z:ℕ=>z%3) de
  change (x^t+1)%3=((x+1)*R)%3 at rr
  have lm : (x^t+1)%3=2 := by rw [Nat.add_mod,pr]
  have rm : (x+1)%3=2 := by rw [Nat.add_mod,rx]
  rw [lm,Nat.mul_mod,rm] at rr
  have rr' : R%3=1 := by omega
  have cr : c%3=2 := by rw [rc,Nat.mul_mod,rt] at rr'; omega
  obtain ⟨q,qp,qc,qr⟩:=exists_prime_mod3 c cr
  have qR : q∣R := rc ▸ qc.trans (dvd_mul_left _ _)
  refine ⟨q,qp,qr,de ▸ qR.trans (dvd_mul_left _ _),?_⟩
  intro old
  have qne : q≠t := fun eq=>tc (by simpa only [eq] using qc)
  have no : ¬q∣t := fun d=>qne ((Nat.prime_dvd_prime_iff_eq qp tp).mp d)
  have zero := val q qp old
  rw [Nat.factorization_eq_zero_of_not_dvd no] at zero
  have pos := (qp.dvd_iff_one_le_factorization rn).mp qR
  omega

theorem at_layer {b t m:ℕ} (even:2∣b) (tp:t.Prime) (ot:Odd t) (rt:t%3=2)
    (tb:t∣b+1) (rb:b%3=1) (om:Odd m) (j:ℕ) (dj:t^(j+1)∣m) :
    ∃p:ℕ,p.Prime ∧ p%3=2 ∧ p∣b^m+1 ∧ orderOf (-(b:ZMod p))=t^(j+1) := by
  let x := b^(t^j)
  have oj := ot.pow (n:=j)
  have tx : t∣x+1 := tb.trans (by simpa only [one_pow,x] using oj.nat_add_dvd_pow_add_pow b 1)
  have rx : x%3=1 := by dsimp [x]; rw [Nat.pow_mod,rb,one_pow]; decide
  have ex : 2∣x := dvd_pow even (pow_ne_zero _ tp.ne_zero)
  obtain ⟨p,pp,pr,new,old⟩:=fresh ex rx tp ot rt tx
  let g := -(b:ZMod p)
  have collapse : g^(t^j)=-(x:ZMod p) := by simp only [g,x,oj.neg_pow,Nat.cast_pow]
  have early : ¬g^(t^j)=1 := by
    rw [collapse]
    intro bad
    apply old
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -bad
  have full : g^(t^(j+1))=1 := by
    have z:=(ZMod.natCast_eq_zero_iff _ _).mpr new
    push_cast at z
    rw [pow_succ t j,pow_mul,collapse,ot.neg_pow]
    linear_combination -z
  let _ : Fact t.Prime := ⟨tp⟩
  have ord:=orderOf_eq_prime_pow (p:=t) (n:=j) early full
  obtain ⟨k,mk⟩:=dj
  have ok:=(Nat.odd_mul.mp (mk ▸ om)).2
  have div : p∣b^m+1 := by
    rw [mk,pow_mul]
    apply Dvd.dvd.trans _ (by simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (b^(t^(j+1))) 1)
    simpa only [x,pow_succ t j,pow_mul] using new
  exact ⟨p,pp,pr,div,ord⟩

end ResidualFresh
#print axioms ResidualFresh.at_layer

/- Joint valuation count. @strantalis (3114c9ad47) bounds each removed
valuation separately, following the new-prime method also used by
@AlfredMelson (349fbeca3b). Here the largest prime divisor of an order
identifies the source prime and its valuation identifies the depth. Thus
witnesses from different prime towers are also distinct. -/

namespace ResidualJointDepth
open Finset ResidualProduct
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (core_setup big_notMem)

abbrev B : ℕ := 2^64
noncomputable def H (q:ℕ) := orderOf (-(B:ZMod q))
private def Tag (q t j:ℕ) := t^j∣H q ∧ ∃e:ℕ,0<e ∧ e<t ∧ H q∣e*t^j

private theorem tag_inj {q t s j k : ℕ} (tp : t.Prime) (sp : s.Prime)
    (a : Tag q t (j+1)) (b : Tag q s (k+1)) : t=s ∧ j=k := by
  have maxLe {t s j k:ℕ} (tp:t.Prime) (sp:s.Prime) (l:Tag q t (j+1)) (r:Tag q s (k+1)) : t ≤ s := by
    obtain ⟨_,e,ep,es,div⟩ := r
    have td := (dvd_pow_self t (by omega : j+1≠0)).trans (l.1.trans div)
    rcases tp.dvd_mul.mp td with h|h
    · have := Nat.le_of_dvd ep h
      omega
    · exact ((Nat.prime_dvd_prime_iff_eq tp sp).mp (tp.dvd_of_dvd_pow h)).le
  obtain rfl : t=s := le_antisymm (maxLe tp sp a b) (maxLe sp tp b a)
  have ej {i z:ℕ} (l:Tag q t (i+1)) (r:Tag q t (z+1)) : i+1≤z+1 := by
    obtain ⟨_,e,ep,et,d⟩ := r
    have cop := (tp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ep et)).pow_left (i+1)
    have dv := cop.dvd_of_dvd_mul_left (l.1.trans d)
    exact (pow_le_pow_iff_right₀ tp.one_lt).mp (Nat.le_of_dvd (pow_pos tp.pos _) dv)
  exact ⟨rfl,by have := ej a b; have := ej b a; omega⟩

private theorem witness {a m t j:ℕ} (shape:a=64*m) (om:Odd m) (tg:t∈G a)
    (jl:j<a.factorization t) :
    ∃q:ℕ,q.Prime ∧ q%3=2 ∧ q∣2^a+1 ∧ Tag q t (j+1) := by
  obtain ⟨tm,tr,seed⟩:=mem_filter.mp tg
  have tp:=Nat.prime_of_mem_primeFactors tm
  have ot:=((even_two.pow_of_ne_zero (by have := om.pos; omega : a≠0)).add_odd odd_one).of_dvd_nat seed
  have tc : Nat.Coprime t 64 := ot.coprime_two_right.pow_right 6
  have dj : t^(j+1)∣m := (tc.pow_left (j+1)).dvd_of_dvd_mul_left
    (shape ▸ (tp.pow_dvd_iff_le_factorization (by have :=om.pos; omega : a≠0)).mpr (by omega))
  let e := H t
  have hs : t∣2^(64*m)+1 := by rwa [←shape]
  obtain ⟨em,ed⟩:=ResidualOrder.period tp om hs
  change orderOf (-((2:ZMod t)^64))∣m at em
  have em' : e∣m := by simpa only [e,H,B,Nat.cast_pow,Nat.cast_ofNat] using em
  have eo : Odd e := om.of_dvd_nat em'
  have es : e<t := by
    have cut : 256*e∣t-1 := by simpa only [e,H,B,Nat.cast_pow,Nat.cast_ofNat] using ed
    have low := Nat.le_of_dvd (show 0<t-1 by have:=tp.two_le; omega) cut
    omega
  have ep:=eo.pos
  have cp := (tp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ep es)).symm.pow_right (j+1)
  have both := cp.mul_dvd_of_dvd_of_dvd em' dj
  obtain ⟨v,mv⟩:=both
  let u:=t^(j+1)*v
  have mu : m=e*u := by rw [mv]; dsimp [u]; exact Nat.mul_assoc ..
  have ou := (Nat.odd_mul.mp (mu ▸ om)).2
  let x:=B^e
  have rx : x%3=1 := by dsimp [x]; rw [Nat.pow_mod,show B%3=1 by decide,one_pow]; decide
  have tx : t∣x+1 := by
    have root:=pow_orderOf_eq_one (-(B:ZMod t))
    change (-(B:ZMod t))^e=1 at root
    rw [eo.neg_pow] at root
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [x,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    linear_combination -root
  have layer : t^(j+1)∣u := dvd_mul_right _ _
  have evenX : 2 ∣ x := dvd_pow (show 2 ∣ B by decide) ep.ne'
  obtain ⟨q,qp,qr,qs,ord⟩:=ResidualFresh.at_layer evenX tp ot tr tx rx ou j layer
  have qb : q∣2^a+1 := by
    rw [shape,mu,pow_mul]
    simpa only [x,B,pow_mul] using qs
  have collapse : (-(B:ZMod q))^e=-(x:ZMod q) := by simp only [eo.neg_pow,x,Nat.cast_pow]
  have ord' : orderOf ((-(B:ZMod q))^e)=t^(j+1) := by rwa [collapse]
  have low : t^(j+1)∣H q := ord' ▸ orderOf_pow_dvd e
  have high : H q∣e*t^(j+1) := orderOf_dvd_of_pow_eq_one (by rw [pow_mul,←ord']; exact pow_orderOf_eq_one _)
  exact ⟨q,qp,qr,qb,low,e,ep,es,high⟩

private theorem capture {n a m:ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (size : ∀z∈S,128≤z ∧ S.card+3≤z)
    (adm : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (dy : padicValNat 2 n=a) (pos:0<a) (shape:a=64*m) (five : 5∣n) :
    ∀q:ℕ,q.Prime → q%3=2 → q∣2^a+1 → q∈S := by
  have twon : 2∣n := dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
  obtain ⟨_,big,K,K',P,pr,ker,_,bal,mem⟩:=core_setup hn hs size adm twon
  obtain ⟨_,source,uniq,_⟩:=facts pr ker bal
  have f : 5∈P := (mem 5).mpr ⟨by norm_num,by decide,five,big_notMem big (by decide)⟩
  intro q qp qr qs
  by_contra out
  have q2 : q≠2 := (even_two.pow_of_ne_zero pos.ne').add_one.ne_two_of_dvd_nat qs
  have inside := source q qp q2 out (by simpa only [dy] using qs)
  have eq := uniq 3 Nat.prime_three (by decide) (big_notMem big (by decide)) q inside 5 f (by omega) (by decide)
  have no : ¬5∣2^a+1 := by
    rw [shape,pow_mul]
    have x : (2^64)^m%5=1 := by rw [Nat.pow_mod,show 2^64%5=1 by decide,one_pow]; decide
    omega
  exact no (by simpa only [eq] using qs)

theorem joint {n a : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (size : ∀z∈S,128≤z ∧ S.card+3≤z)
    (adm : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (dy : padicValNat 2 n=a) (res : a%128=64) (five : 5∣n) (anchor : 274177∈S ∨ 137089∈S) :
    (∑t∈G a,a.factorization t)+(D a).card+2≤S.card ∧ S.card≤518 := by
  classical
  let m:=2*(a/128)+1
  have om : Odd m := ⟨a/128,rfl⟩
  have sh : a=64*m := by dsimp [m]; omega
  have cap := capture hn hs size adm dy (by omega) sh five
  let I : Finset (Σ _t:ℕ,ℕ) := (G a).sigma (fun t=>range (a.factorization t))
  have rows (i : Σ _t:ℕ,ℕ) (hi:i∈I) := witness (t:=i.1) (j:=i.2) sh om (mem_sigma.mp hi).1 (mem_range.mp (mem_sigma.mp hi).2)
  choose! f prime residue seed tag using rows
  let W:=I.image f
  have incl : W⊆S := by
    intro w h
    obtain ⟨i,hi,rfl⟩:=mem_image.mp h
    exact cap _ (prime i hi) (residue i hi) (seed i hi)
  have sz : W.card=∑t∈G a,a.factorization t := by
    change (I.image f).card=_
    rw [card_image_of_injOn,show I=(G a).sigma (fun t=>range (a.factorization t)) from rfl,card_sigma]
    · simp
    · intro i hi j hj eq
      have it:=Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_sigma.mp hi).1).1
      have jt:=Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_sigma.mp hj).1).1
      have fi:=tag i hi
      rw [eq] at fi
      obtain ⟨h₁,h₂⟩:=tag_inj it jt fi (tag j hj)
      rcases i with ⟨p,u⟩
      rcases j with ⟨q,v⟩
      dsimp only at h₁ h₂
      subst q
      subst v
      rfl
  have allTwo {w:ℕ} (hw:w∈W) : w%3=2 := by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hw
    exact residue i hi
  have allOne {q:ℕ} (hq:q∈D a) : q%3=1 := (ResidualEdges.lost res hq).2.1
  have sep : Disjoint W (D a) := disjoint_left.mpr (fun q w d=>by have := allTwo w; have := allOne d; omega)
  have subD : D a⊆S := union_subset_right (shared_subset hn hs dy (by omega))
  have sub := union_subset incl subD
  obtain ⟨z,zp,zb,zr⟩:=exists_prime_mod3 (B+1) (by decide : (B+1)%3=2)
  have zs := cap z zp zr (by rw [sh,pow_mul]; exact zb.trans (by simpa only [one_pow] using om.nat_add_dvd_pow_add_pow B 1))
  have one : H z=1 := by
    have v := (ZMod.natCast_eq_zero_iff _ _).mpr zb
    push_cast at v
    have nz : -(B:ZMod z)=1 := by linear_combination -v
    rw [H,nz,orderOf_one]
  have zoff : z∉W∪D a := by
    intro h
    rcases mem_union.mp h with w|d
    · obtain ⟨i,hi,eq⟩:=mem_image.mp w
      have fi:=(tag i hi).1
      rw [eq,one] at fi
      have tp:=Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_sigma.mp hi).1).1
      exact tp.not_dvd_one ((dvd_pow_self i.1 (by omega : i.2+1≠0)).trans fi)
    · have := allOne d
      omega
  have reserve (u:ℕ) (us:u∈S) (ur:u%3=1) (small:u≤274177) :
      (∑t∈G a,a.factorization t)+(D a).card+2≤S.card := by
    have uoff : u∉insert z (W∪D a) := by
      intro h
      rcases mem_insert.mp h with eq|h
      · omega
      rcases mem_union.mp h with w|d
      · have := allTwo w
        omega
      · have := (ResidualEdges.lost res d).2.2.1
        omega
    have h:=card_le_card (insert_subset us (insert_subset zs sub))
    rw [card_insert_of_notMem uoff,card_insert_of_notMem zoff,card_union_of_disjoint sep,sz] at h
    omega
  exact ⟨anchor.elim (fun h=>reserve _ h (by decide) (by decide)) (fun h=>reserve _ h (by decide) (by decide)),
    ResidualSupportCap.cap (fun q h=>(size q h).2) adm anchor⟩

end ResidualJointDepth
#print axioms ResidualJointDepth.joint
