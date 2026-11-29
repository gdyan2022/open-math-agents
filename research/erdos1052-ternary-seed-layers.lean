import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! Distinct primes of class 19 modulo 24 in the successive factors produced
by tripling an odd exponent. The quadratic-residue observation for odd
binary powers, and the mod-8 prime extraction in squarefree cyclotomic
degrees, appear in the work of @aroth01 and @witeg4. Here the repeated
3-power levels have residue 1 before their single factor 3 is removed.
@drdedge's cubic_block_count (3b18bad765) uses a tripling tower to
charge multiplicity in an external factor. Here each level has a new
prime of exact order and odd multiplicity inside the binary seed.
The unitary-divisor product below is due to @adammcarter via @ubuwaits. -/
namespace TernarySeedLayers
open Finset

def core (x : ℕ) : ℕ := (x*(x-1)+1)/3

theorem core_facts {x : ℕ} (hx : x%3=2) (eight : x%8=0) :
    3*core x=x*(x-1)+1 ∧ core x%3=1 ∧ core x%8=3 ∧
    (x+1)*(3*core x)=x^3+1 := by
  let t := x/3
  have xt : x=3*t+2 := by dsimp [t];omega
  have b : x*(x-1)+1 = 3*(3*(t*(t+1))+1) := by
    rw [xt,show 3*t+2-1=3*t+1 by omega];ring
  have c : core x=3*(t*(t+1))+1 := by simp [core,b]
  have factor : 3*core x=x*(x-1)+1 := by rw [b,c]
  refine ⟨factor,by rw [c];omega,?_,?_⟩
  · have mod : (x*(x-1)+1)%8=1 := by simp [Nat.add_mod,Nat.mul_mod,eight]
    rw [←factor] at mod
    omega
  · rw [factor,xt,show 3*t+2-1=3*t+1 by omega];ring

theorem extract {D : ℕ} (hD : D%8=3)
    (classes : ∀q∈D.primeFactors, q%8=1 ∨ q%8=3) :
    ∃q∈D.primeFactors, q%8=3 ∧ Odd (D.factorization q) := by
  by_contra! no
  have dz : D≠0 := by omega
  have cast {q j : ℕ} (m : q%8=j) (j8 : j<8) : (q:ZMod 8)=(j:ℕ) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (by simpa [Nat.ModEq,Nat.mod_eq_of_lt j8] using m)
  have each (q : ℕ) (hq : q∈D.primeFactors) : (q:ZMod 8)^D.factorization q=1 := by
    rcases classes q hq with o|t
    · rw [show (q:ZMod 8)=1 from cast o (by decide),one_pow]
    · obtain ⟨e,he⟩ := Nat.not_odd_iff_even.mp (no q hq t)
      rw [show (q:ZMod 8)=3 from cast t (by decide),he,←two_mul,pow_mul]
      simp [show (3:ZMod 8)^2=1 by decide]
  have prod : (∏q∈D.primeFactors, (q:ZMod 8)^D.factorization q)=1 := prod_eq_one each
  have eq := congrArg (fun s : ℕ => (s:ZMod 8)) (Nat.prod_primeFactors_pow_factorization dz)
  push_cast at eq
  have bad := (prod.symm.trans eq.symm).trans (cast hD (by decide))
  exact (by decide : (1:ZMod 8)≠3) bad

theorem fresh {x q : ℕ} (hx : x%3=2) (eight : x%8=0) (pq : q.Prime)
    (d : q∣core x) : ¬ q∣x+1 := by
  obtain ⟨hb,mod,_,_⟩ := core_facts hx eight
  have q3 : q≠3 := by rintro rfl;have h := Nat.mod_eq_zero_of_dvd d;omega
  intro old
  have eq : (x+1)*(x-2)+3 = x*(x-1)+1 := by
    have rep : x=(x-2)+2 := by omega
    generalize h : x-2 = t at *
    rw [rep,show t+2-1=t+1 by omega];ring
  have dsum : q∣(x+1)*(x-2)+3 := eq ▸ hb ▸ dvd_mul_of_dvd_right d 3
  have d3 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left old (x-2))).mpr dsum
  exact q3 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp d3)

theorem class_three {x q : ℕ} (hx : x%3=2) (eight : x%8=0) (pq : q.Prime)
    (d : q∣core x) : q%3=1 := by
  let : Fact q.Prime := ⟨pq⟩
  have f := (core_facts hx eight).2.2.2
  have dd : q∣x^3+1 := f ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right d 3) (x+1)
  have eq : (x:ZMod q)^3 + 1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff ..).mpr dd
  have no := fresh hx eight pq d
  have ne : -(x:ZMod q)≠1 := fun h => no ((ZMod.natCast_eq_zero_iff ..).mp (by push_cast; linear_combination -h))
  have cube : (-(x:ZMod q))^3=1 := by linear_combination -eq
  have nz : -(x:ZMod q)≠0 := by intro z;rw [z] at cube;norm_num at cube
  have ord : orderOf (-(x:ZMod q)) = 3 := orderOf_eq_prime cube ne
  have h := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at h
  have := pq.two_le
  omega

def binary (m j : ℕ) : ℕ := 2^(m*3^j)
theorem binary_residue {m : ℕ} (odd : Odd m) (large : 3 ≤ m) (j : ℕ) :
    binary m j%3=2 ∧ binary m j%8=0 := by
  have expodd := odd.mul ((by decide : Odd 3).pow : Odd (3^j))
  have nl : 3 ≤ m*3^j := by
    have pos : 0<3^j := by positivity
    exact large.trans (Nat.le_mul_of_pos_right _ pos)
  constructor
  · obtain ⟨u,eq⟩ := expodd
    have hz : ((2:ZMod 3)^(m*3^j))=2 := by
      rw [eq,pow_add,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow,pow_one,one_mul]
    have zmod : ((binary m j:ℕ):ZMod 3)=(2:ℕ) := by simpa [binary] using hz
    exact (ZMod.natCast_eq_natCast_iff _ _ 3).mp zmod
  · have d := (pow_dvd_pow (2:ℕ) nl)
    exact Nat.mod_eq_zero_of_dvd d

theorem binary_succ (m j : ℕ) : binary m (j+1)=(binary m j)^3 := by
  simp only [binary,pow_succ,mul_assoc,pow_mul]

theorem level_order {m j q : ℕ} (odd : Odd m) (large : 3 ≤ m) (pq : q.Prime)
    (d : q∣core (binary m j)) : orderOf (-(2:ZMod q)^m)=3^(j+1) := by
  let : Fact q.Prime := ⟨pq⟩
  let x := binary m j
  obtain ⟨h3,h8⟩ := binary_residue odd large j
  have f := (core_facts h3 h8).2.2.2
  have dv : q∣x^3+1 := f ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right d 3) (x+1)
  have eq : (x:ZMod q)^3+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff ..).mpr dv
  have ne : -(x:ZMod q)≠1 := fun h => fresh h3 h8 pq d
    ((ZMod.natCast_eq_zero_iff ..).mp (by push_cast; linear_combination -h))
  have cube : (-(x:ZMod q))^3=1 := by linear_combination -eq
  have flip : (-(2:ZMod q)^m)^(3^j)=-(x:ZMod q) := by
    rw [((by decide : Odd 3).pow : Odd (3^j)).neg_pow]
    simp [x,binary,pow_mul]
  apply orderOf_eq_prime_pow
  · rwa [flip]
  · rw [pow_succ,pow_mul,flip,cube]

theorem valuation_at {a b c q : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (na : ¬q∣a) (nb : ¬q∣b) : (a*(b*c)).factorization q=c.factorization q := by
  simp only [Nat.factorization_mul ha.ne' (Nat.mul_pos hb hc).ne',Nat.factorization_mul hb.ne' hc.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd na,Nat.factorization_eq_zero_of_not_dvd nb,zero_add]

theorem many {m : ℕ} (odd : Odd m) (large : 3 ≤ m) (k : ℕ)
    (classes : ∀q∈(binary m k+1).primeFactors, q%8=1 ∨ q%8=3) :
    ∃ W : Finset ℕ, W.card=k ∧ (∀j<k, ∃q∈W, orderOf (-(2:ZMod q)^m)=3^(j+1)) ∧
      ∀q∈W, q∈(binary m k+1).primeFactors ∧ q%24=19 ∧ Odd ((binary m k+1).factorization q) := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp,by simp⟩
  | succ k ih =>
    let x := binary m k
    have ⟨h3,h8⟩ := binary_residue odd large k
    have ⟨_,c3,c8,prod⟩ := core_facts h3 h8
    change (x+1)*(3*core x)=x^3+1 at prod
    change core x%3=1 at c3
    change core x%8=3 at c8
    have xpos : 0<core x := by omega
    have mult : binary m (k+1)+1=(x+1)*(3*core x) := by rw [binary_succ];exact prod.symm
    have old : x+1∣binary m (k+1)+1 := mult ▸ dvd_mul_right _ _
    have nc : core x∣binary m (k+1)+1 := mult ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have z := Nat.succ_ne_zero (binary m (k+1))
    have oldSub := Nat.primeFactors_mono old z
    have ns := Nat.primeFactors_mono nc z
    obtain ⟨W, size, ranks, previous⟩ := ih (fun q hq => classes q (oldSub hq))
    obtain ⟨q,hq,qt,qe⟩ := extract c8 (fun q hq => classes q (ns hq))
    have pq := Nat.prime_of_mem_primeFactors hq
    have qd := Nat.dvd_of_mem_primeFactors hq
    have qnew := fresh h3 h8 pq qd
    have q1 := class_three h3 h8 pq qd
    have q3 : ¬q∣3 := fun dv => by
      have := (Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp dv
      omega
    have notW : q∉W := fun h => qnew (Nat.dvd_of_mem_primeFactors (previous q h).1)
    refine ⟨insert q W,by rw [card_insert_of_notMem notW,size],?_,?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le (by omega : j≤k) with lt|rfl
      · obtain ⟨r,hr,eq⟩ := ranks j lt
        exact ⟨r,mem_insert_of_mem hr,eq⟩
      · exact ⟨q,mem_insert_self ..,level_order odd large pq qd⟩
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · refine ⟨ns hq,by omega,?_⟩
      rw [mult,valuation_at (by omega) (by decide) xpos qnew q3];exact qe
    · obtain ⟨rp,rclass,ro⟩ := previous r hr
      refine ⟨oldSub rp,rclass,?_⟩
      have pr := Nat.prime_of_mem_primeFactors rp
      have nd : ¬r∣core x := fun d => fresh h3 h8 pr d (Nat.dvd_of_mem_primeFactors rp)
      have nr : ¬r∣3 := fun d => by
        have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp d
        omega
      rw [mult,mul_comm (x+1),mul_assoc,valuation_at (by decide) xpos (by omega) nr nd]
      exact ro

theorem seed_class {m q : ℕ} (odd : Odd m) (pr : q.Prime) (hit : q∣2^m+1) :
    q%8=1 ∨ q%8=3 := by
  let _ : Fact q.Prime := ⟨pr⟩
  have mpos : m≠0 := by rintro rfl; simp at odd
  have d : 2∣2^m := dvd_pow_self 2 mpos
  have q2 : q≠2 := by
    rintro rfl
    omega
  obtain ⟨k,rfl⟩ := odd
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at z
  have neg : (2 : ZMod q)^(2*k+1) = -1 := by linear_combination z
  apply (ZMod.exists_sq_eq_neg_two_iff q2).mp
  refine ⟨(2:ZMod q)^(k+1),?_⟩
  rw [← pow_add,show k+1+(k+1)=(2*k+1)+1 by omega,pow_succ,neg]
  ring

theorem odd_exponent_layers {m : ℕ} (odd : Odd m) (large : 3 ≤ m) (k : ℕ) :
    ∃ W : Finset ℕ, W.card=k ∧ (∀j<k, ∃q∈W, orderOf (-(2:ZMod q)^m)=3^(j+1)) ∧
      ∀q∈W, q∈(binary m k+1).primeFactors ∧ q%24=19 ∧ Odd ((binary m k+1).factorization q) :=
  many odd large k fun q hq => seed_class (odd.mul ((by decide : Odd 3).pow : Odd (3^k)))
    (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)

def oddRows (n : ℕ) := n.primeFactors.erase 2
def shift (n p : ℕ) : ℕ := p^(n.factorization p)+1
def oddDonors (n q : ℕ) := (oddRows n).filter (fun p => Odd ((shift n p).factorization q))

theorem overall {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∈n.primeFactors) :
    (2^n.factorization 2+1)*(∏p∈oddRows n,shift n p)=2*n := by
  obtain ⟨hp,hpdt⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hp.ne'] at hpdt
  calc _ = ∏p∈n.primeFactors,shift n p := mul_prod_erase _ _ two
       _ = 2*n := by simpa only [shift,add_comm] using hpdt

theorem donation_parity {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∈n.primeFactors)
    (pq : q.Prime) (q2 : q≠2) (seed : Odd ((2^n.factorization 2+1).factorization q)) :
    Even (n.factorization q) ↔ Odd (oddDonors n q).card := by
  have eq := congrArg (fun v : ℕ => v.factorization q) (overall hn two)
  have nz : ∀p∈oddRows n, shift n p≠0 := fun _ _ => Nat.succ_ne_zero _
  have not2 : ¬q∣2 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp h)
  simp only [Nat.factorization_mul (Nat.succ_ne_zero _) (prod_ne_zero_iff.mpr nz),
    Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd not2, zero_add,Nat.factorization_prod_apply nz] at eq
  unfold oddDonors
  rw [←odd_sum_iff_odd_card_odd,←eq,Nat.even_add]
  exact ⟨fun h => Nat.not_even_iff_odd.mp (fun e => (Nat.not_even_iff_odd.mpr seed) (h.mpr e)),
    fun h => iff_of_false (Nat.not_even_iff_odd.mpr seed) (Nat.not_even_iff_odd.mpr h)⟩

theorem donor_restriction {n q p : ℕ} (pq : q.Prime) (res : q%24=19)
    (hp : p∈oddDonors n q) : p≠q ∧ Odd (n.factorization p) ∧ ¬IsSquare (p:ZMod q) := by
  let : Fact q.Prime := ⟨pq⟩
  obtain ⟨mem,dv⟩ := mem_filter.mp hp
  obtain ⟨_,mem⟩ := mem_erase.mp mem
  have one := dv.pos
  have hd := (pq.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mpr one
  have pp := Nat.prime_of_mem_primeFactors mem
  have positive : 0<n.factorization p := pp.factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp mem).2.2 (Nat.dvd_of_mem_primeFactors mem)
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  change (((p^(n.factorization p)+1:ℕ):ZMod q))=0 at hcast
  push_cast at hcast
  have inv : (p:ZMod q)^n.factorization p = -1 := by linear_combination hcast
  have forbidden : ¬IsSquare (-1:ZMod q) := fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) (by omega)
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    simp [Nat.ne_of_gt positive] at hcast
  · apply Nat.not_even_iff_odd.mp
    rintro ⟨v,hv⟩
    apply forbidden
    exact ⟨(p:ZMod q)^v,by rw [←inv,hv,pow_add]⟩
  · intro hs
    exact forbidden (inv ▸ hs.pow _)

theorem cost {q e : ℕ} (res : q%24=19) :
    (q^e+1).factorization 2 = if Even e then 1 else 2 := by
  have q8 : (q:ZMod 8)=3 := (ZMod.natCast_eq_natCast_iff q 3 8).mpr (by dsimp [Nat.ModEq];omega)
  have wr {v j : ℕ} (hh : (v:ZMod 8)=(j:ℕ)) (lt : j<8) : v%8=j :=
    by simpa [Nat.ModEq,Nat.mod_eq_of_lt lt] using (ZMod.natCast_eq_natCast_iff _ _ 8).mp hh
  have p {t : ℕ} : 2^t∣q^e+1 ↔ t≤(q^e+1).factorization 2 :=
    Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)
  split_ifs with h
  · obtain ⟨j,eq⟩ := h
    have hmod : (q^e+1)%8=2 := wr (j:=2) (by
      push_cast;rw [q8,eq,←two_mul,pow_mul,show (3:ZMod 8)^2=1 by decide,one_pow];decide) (by decide)
    have lo := p (t:=1);have hi := p (t:=2)
    omega
  · obtain ⟨j,eq⟩ := Nat.not_even_iff_odd.mp h
    have hmod : (q^e+1)%8=4 := wr (j:=4) (by
      push_cast;rw [q8,eq,pow_add,pow_mul,show (3:ZMod 8)^2=1 by decide,one_pow];decide) (by decide)
    have lo := p (t:=2);have hi := p (t:=3)
    omega

theorem dyadic_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∈n.primeFactors)
    (W : Finset ℕ) (rows : W ⊆ oddRows n)
    (facts : ∀q∈W, q%24=19 ∧ Odd ((2^n.factorization 2+1).factorization q)) :
    (oddRows n).card+W.card ≤ n.factorization 2+1+(W.filter (fun q => Odd (oddDonors n q).card)).card := by
  let O := oddRows n
  let f := fun q => (shift n q).factorization 2
  let C := W.filter (fun q => ¬Odd (oddDonors n q).card)
  have a := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors two)
  have ev : Even (2^n.factorization 2 : ℕ) := even_two.pow_of_ne_zero a.ne'
  have seed2 : ¬2∣2^n.factorization 2+1 := by rw [←even_iff_two_dvd];exact Nat.not_even_iff_odd.mpr ev.add_one
  have nz : ∀p∈O, shift n p≠0 := fun _ _ => Nat.succ_ne_zero _
  have eq := congrArg (fun v : ℕ => v.factorization 2) (overall hn two)
  change ((2^n.factorization 2+1)*(∏p∈O,shift n p)).factorization 2=(2*n).factorization 2 at eq
  simp only [Nat.factorization_mul (Nat.succ_ne_zero _) (prod_ne_zero_iff.mpr nz),
    Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd seed2, zero_add,Nat.factorization_prod_apply nz,Nat.Prime.factorization_self Nat.prime_two] at eq
  have base (p : ℕ) (hp : p∈O) : 1≤f p := by
    obtain ⟨p2,pm⟩ := mem_erase.mp hp
    have op := (Nat.prime_of_mem_primeFactors pm).odd_of_ne_two p2
    apply (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp
    exact (even_iff_two_dvd).mp (op.pow.add_odd odd_one)
  have extra (q : ℕ) (hq : q∈C) : 2≤f q := by
    obtain ⟨qw,nd⟩ := mem_filter.mp hq
    obtain ⟨q2,qn⟩ := mem_erase.mp (rows qw)
    obtain ⟨res,odd⟩ := facts q qw
    have ne : ¬ Even (n.factorization q) := fun e => nd ((donation_parity hn two (Nat.prime_of_mem_primeFactors qn) q2 odd).mp e)
    change 2≤(q^n.factorization q+1).factorization 2
    rw [cost res,if_neg ne]
  have bound : C.card ≤ ∑p∈O,(f p-1) := calc
    _ = ∑_p∈C,1 := by simp
    _ ≤ ∑p∈C,(f p-1) := sum_le_sum fun p hp => by have := extra p hp;omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans rows) (by intros;omega)
  have split : (∑p∈O,f p) = O.card+∑p∈O,(f p-1) := calc
    _ = ∑p∈O,(1+(f p-1)) := sum_congr rfl fun p hp => by have := base p hp; omega
    _ = _ := by rw [sum_add_distrib];simp
  have count := W.card_filter_add_card_filter_not (fun q => Odd (oddDonors n q).card)
  change (W.filter (fun q => Odd (oddDonors n q).card)).card + C.card = W.card at count
  change (∑p∈O,f p)=1+n.factorization 2 at eq
  change O.card+W.card≤_
  omega

theorem unitary_layers {n m k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd m) (large : 3 ≤ m) (form : n.factorization 2=m*3^k) :
    ∃ W : Finset ℕ, W.card=k ∧ (∀j<k, ∃q∈W, orderOf (-(2:ZMod q)^m)=3^(j+1)) ∧
      (∀q∈W, q∈oddRows n ∧ q%24=19 ∧ Odd ((2^n.factorization 2+1).factorization q)) ∧
      (oddRows n).card+k≤n.factorization 2+1+(W.filter (fun q => Odd (oddDonors n q).card)).card := by
  obtain ⟨W,card,rank,inside⟩ := odd_exponent_layers odd large k
  have apos : 0<n.factorization 2 := by rw [form];positivity
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,(Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr apos,hn.2.ne'⟩
  have mem (q : ℕ) (hq : q∈W) : q∈oddRows n ∧ q%24=19 ∧ Odd ((2^n.factorization 2+1).factorization q) := by
    obtain ⟨src,res,qo⟩ := inside q hq
    have pq := Nat.prime_of_mem_primeFactors src
    have qs := Nat.dvd_of_mem_primeFactors src
    change q∣2^(m*3^k)+1 at qs
    rw [←form] at qs
    have dv : q∣2*n := (overall hn two) ▸ dvd_mul_of_dvd_left qs _
    have q2 : ¬q∣2 := fun h => by have := (Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp h;omega
    refine ⟨mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr ⟨pq,(pq.dvd_mul.mp dv).resolve_left q2,hn.2.ne'⟩⟩,res,?_⟩
    simpa only [form,binary] using qo
  refine ⟨W,card,rank,mem,?_⟩
  rw [←card]
  exact dyadic_budget hn two W (fun q hq => (mem q hq).1) (fun q hq => (mem q hq).2)

end TernarySeedLayers
