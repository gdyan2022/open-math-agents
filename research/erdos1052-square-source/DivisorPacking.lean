import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1
import Mathlib

/-! Simultaneous primitive divisors at all odd prime-power components of a
unitary perfect number. Each source contributes every divisor layer whose
complementary quotient is odd. At each recipient the total number of layers
is bounded by its exponent in the actual number. This gives additive,
multiplicative, shared-source and square-factor consequences.

The odd-base primitive divisor theorem is replayed from @futurum-dev,
22b1c514cf. The component-shift formulation of the question is @ryansolves',
and the unitary divisor product and support identities are from its ancestors.
-/
/- The odd-base primitive divisor construction replays @futurum-dev, commit 22b1c514cf. -/
namespace SquareOddPrimitive
open Finset Polynomial
open scoped Classical

theorem root_of_factor {p k z : ℕ} (hp : p.Prime)
    (hd : p ∣ (eval (z : ℤ) (cyclotomic k ℤ)).natAbs) :
    IsRoot (cyclotomic k (ZMod p)) (z : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : (z : ZMod p) = Int.castRingHom (ZMod p) (z : ℤ) := by simp
  rw [IsRoot.def, ← map_cyclotomic_int k (ZMod p), eval_map, hcast,
    eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply Int.dvd_natAbs.1
  exact_mod_cast hd

theorem double_cyclo_dvd {d z : ℕ} (hd : 0 < d) (hz : 1 < z) :
    (eval (z : ℤ) (cyclotomic (2*d) ℤ)).natAbs ∣ z^d+1 := by
  have hmem : d ∈ (2*d).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
  have h := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem
  have h' := map_dvd (evalRingHom (z : ℤ)) h
  simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at h'
  have hz' : (1:ℤ) < z := by exact_mod_cast hz
  have hne : (z : ℤ)^d - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ hz' hd.ne'))
  have he : (z : ℤ)^(2*d)-1 = ((z:ℤ)^d-1)*((z:ℤ)^d+1) := by rw [mul_comm 2 d,pow_mul]; ring
  rw [he] at h'
  have hv := (mul_dvd_mul_iff_left hne).mp h'
  have heval : (z : ℤ)^d + 1 = ((z^d+1 : ℕ) : ℤ) := by push_cast; rfl
  rw [heval] at hv
  exact Int.natAbs_dvd_natAbs.mpr hv

theorem odd_factor {z d : ℕ} (hz : 3 ≤ z) (hzodd : Odd z) (hd : 1 < d) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ (eval (z : ℤ) (cyclotomic (2*d) ℤ)).natAbs := by
  let v := (eval (z : ℤ) (cyclotomic (2*d) ℤ)).natAbs
  have hv : 2 < v := by
    have h := sub_one_lt_natAbs_cyclotomic_eval (n := 2*d) (q := z) (by omega) (by omega)
    dsimp [v]
    omega
  by_cases ht : 2 ∣ v
  · have evenD : Even d := by
      by_contra h
      have ho : Odd d := Nat.not_even_iff_odd.mp h
      obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hd.ne'
      have hr2 : r ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (he ▸ hrd))
      have hnot {q : ℕ} (hq : q.Prime) (k : ℕ) : q^k ≠ 2*d := by
        intro he
        have h2 : 2 ∣ q^k := he ▸ dvd_mul_right 2 d
        have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.prime_two.dvd_of_dvd_pow h2)
        have hdr : r ∣ q^k := he ▸ hrd.mul_left 2
        have hqr := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hdr)
        omega
      have hroot := root_of_factor Nat.prime_two ht
      have hz1 : (z : ZMod 2) = 1 := by
        rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
        exact Nat.odd_iff.mp hzodd
      rw [hz1, IsRoot.def,eval_one_cyclotomic_not_prime_pow hnot] at hroot
      exact one_ne_zero hroot
    obtain ⟨k,hk⟩ := evenD
    have he : z^d % 4 = 1 := by
      have hz2 : z^2 %4=1 := by obtain ⟨j,hj⟩ := hzodd; rw [hj]; ring_nf; omega
      rw [hk, ← two_mul, pow_mul,Nat.pow_mod,hz2,one_pow]; decide
    have hno : ¬4 ∣ v := fun he' => by
      have h4 := he'.trans (double_cyclo_dvd (d := d) (z := z) (by omega) (by omega))
      omega
    obtain ⟨w,hw⟩ := ht
    obtain ⟨p,hp,hdw⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by omega)
    have hdv : p ∣ v := hw ▸ hdw.mul_left 2
    refine ⟨p,hp,?_,hdv⟩
    rintro rfl
    exact hno (by omega)
  · obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
    exact ⟨p,hp,fun h => ht (h ▸ hp'), hp'⟩

theorem cyclo_order {z N p : ℕ} (hp : p.Prime) (hN : N≠0)
    (hd : p ∣ (eval (z : ℤ) (cyclotomic N ℤ)).natAbs) :
    orderOf (z : ZMod p) = ordCompl[p] N := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero ((ordCompl[p] N : ℕ) : ZMod p) := NeZero.of_not_dvd _ (Nat.not_dvd_ordCompl hp hN)
  have h := root_of_factor hp hd
  have eq : p^N.factorization p * ordCompl[p] N = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hr := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (R:=ZMod p)
    (p:=p) (k:=N.factorization p) (m:=ordCompl[p] N) (μ:=(z:ZMod p))).mp (by rw [eq]; exact h)
  exact hr.eq_orderOf.symm

theorem other_index_prime {z N p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : r≠p)
    (hN : N≠0) (hpz : ¬p∣z) (hd : p∣(eval (z:ℤ) (cyclotomic N ℤ)).natAbs) (hrN : r∣N) :
    r<p := by
  let : Fact p.Prime := ⟨hp⟩
  have hv := Nat.dvd_ordCompl_of_dvd_not_dvd (p:=p) hrN
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm)
  rw [← cyclo_order hp hN hd] at hv
  have hpm : orderOf (z : ZMod p) ∣ p-1 := ZMod.orderOf_dvd_card_sub_one
    (mt (CharP.cast_eq_zero_iff _ _ _).1 hpz)
  have le := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) (hv.trans hpm)
  omega

theorem exceptional_once {z N p : ℕ} (hz : 1<z) (hN : 0<N)
    (hp : p.Prime) (ho : Odd p) (hpN : p∣N)
    (hd : p∣(eval (z:ℤ) (cyclotomic N ℤ)).natAbs) :
    ((eval (z:ℤ) (cyclotomic N ℤ)).natAbs).factorization p ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let k := N/p
  have keq : k*p=N := Nat.div_mul_cancel hpN
  have hk : 0<k := Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos
  have hklt : k<N := by rw [←keq]; exact lt_mul_of_one_lt_right hk hp.one_lt
  have hkdiv : k∣N := keq ▸ dvd_mul_right k p
  let x := z^k
  have hx : 1<x := one_lt_pow₀ hz hk.ne'
  have horder : orderOf (z:ZMod p) ∣ k := by
    rw [cyclo_order hp hN.ne' hd,← Nat.ordCompl_div_of_dvd hp hpN]
    exact Nat.ordCompl_dvd _ _
  have hxg : (x:ZMod p)=1 := by simpa [x] using (orderOf_dvd_iff_pow_eq_one.mp horder)
  have hsub : p∣x-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hx.le,Nat.cast_one,hxg,sub_self])
  have hxn : ¬ p∣x := fun h => by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr h
    exact one_ne_zero (hxg ▸ this)
  have val := padicValNat.pow_sub_pow ho hx hsub hxn (n:=p) hp.ne_zero
  rw [one_pow,padicValNat_self] at val
  have D := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨hkdiv,hklt⟩)
  have E := map_dvd (evalRingHom (z:ℤ)) D
  simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at E
  have ex1 : (z:ℤ)^k-1=((x-1:ℕ):ℤ) := by rw [Nat.cast_sub hx.le]; push_cast; rfl
  have ex2 : (z:ℤ)^N-1=((x^p-1:ℕ):ℤ) := by
    rw [Nat.cast_sub (one_le_pow₀ hx.le),Nat.cast_one,←keq,pow_mul]
    push_cast
    rfl
  rw [ex1,ex2] at E
  have dd := Int.natAbs_dvd_natAbs.mpr E
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at dd
  let V := (eval (z:ℤ) (cyclotomic N ℤ)).natAbs
  have vpos : V≠0 := by
    have le := sub_one_lt_natAbs_cyclotomic_eval (n:=N) (q:=z) (by omega : 1<N) (by omega)
    change z-1<V at le; omega
  have xn : x^p-1≠0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hx hp.ne_zero)
  have g := (Nat.factorization_le_iff_dvd (mul_ne_zero (Nat.sub_ne_zero_of_lt hx) vpos) xn).mpr dd p
  rw [Nat.factorization_mul (Nat.sub_ne_zero_of_lt hx) vpos,Finsupp.add_apply] at g
  rw [Nat.factorization_def _ hp,Nat.factorization_def (x^p-1) hp,val] at g
  change V.factorization p ≤ 1
  omega

/-- Bang's primitive-divisor theorem in the odd-base, even-index range required here. -/
theorem primitive_odd_shift {z e : ℕ} (hz : 3≤z) (ho : Odd z) (he : 2≤e) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣z^e+1 ∧ orderOf (z : ZMod p)=2*e := by
  let N := 2*e
  let V := (eval (z:ℤ) (cyclotomic N ℤ)).natAbs
  have hN : 1<N := by dsimp [N]; omega
  have hD : V∣z^e+1 := double_cyclo_dvd (by omega) (by omega)
  have nz (p : ℕ) (hp : p.Prime) (hd : p∣V) : ¬p∣z := by
    intro hpz
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hpz (by omega : e≠0))).mpr (hd.trans hD))
  by_contra! bad
  have all (p : ℕ) (hp : p.Prime) (hd : p∣V) : p∣N := by
    by_contra hpN
    have hp2 : p≠2 := fun eq => hpN (eq ▸ dvd_mul_right 2 e)
    have o := cyclo_order hp hN.ne_zero hd
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hp).mpr (Or.inr hpN)] at o
    exact bad p hp hp2 (hd.trans hD) o
  obtain ⟨r,hr,hr2,hrd⟩ := odd_factor hz ho (by omega : 1<e)
  have rV : r∣V := hrd
  have rn := all r hr rV
  have uniq (p : ℕ) (hp : p.Prime) (hpV : p∣V) : p=r := by
    by_contra ne
    have a := other_index_prime hp hr (Ne.symm ne) hN.ne_zero (nz _ hp hpV) hpV rn
    have b := other_index_prime hr hp ne hN.ne_zero (nz _ hr rV) rV (all p hp hpV)
    omega
  have once := exceptional_once (by omega : 1<z) hN.le hr (hr.odd_of_ne_two hr2) rn rV
  have hb := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q:=z) hN (by omega)
  change (z-1)^N.totient<V at hb
  have v0 : V≠0 := by omega
  have dv : V∣r := by
    rw [← Nat.factorization_le_iff_dvd v0 hr.ne_zero]
    intro p
    by_cases hp : p.Prime
    · by_cases h : p∣V
      · rw [uniq p hp h,hr.factorization_self]; exact once
      · rw [Nat.factorization_eq_zero_of_not_dvd h]; exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have t := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd rn)
  rw [Nat.totient_prime hr] at t
  have A : r ≤ 2^(r-1) := by have := (r-1).lt_two_pow_self; have := hr.pos; omega
  have B : 2^(r-1) ≤ (z-1)^N.totient :=
    (Nat.pow_le_pow_right (by decide : 0<2) t).trans (Nat.pow_le_pow_left (by omega) _)
  have := Nat.le_of_dvd hr.pos dv
  omega


end SquareOddPrimitive

/- Count all divisor layers at all odd prime-power sources at once. A source
can send at most one layer to a given prime, by the exact multiplicative
order. Distinct sources sending to the same prime consume separate factors
in the unitary divisor sum. -/
namespace SquareDivisorPacking
open Finset
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

def indices (e m:ℕ) := e.divisors.filter (fun d => 2≤d ∧ m∣d ∧ Odd (e/d))
def layers (n m:ℕ) := (n.primeFactors.erase 2).sigma (fun q => indices (n.factorization q) m)
def recipients (n m:ℕ) := n.primeFactors.filter (fun r => 2*m∣r-1)

private theorem balance {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) :
    ∏q∈n.primeFactors,(1+q^n.factorization q)=2*n :=
  (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2

/-- No assumptions on the number of simple primes or on the modulus m. -/
theorem packed {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (m:ℕ) :
    ∃g : (Σ _ : ℕ, ℕ) → ℕ,
      (∀s∈layers n m, g s∈recipients n m ∧ (g s).Prime ∧ g s≠2 ∧
        g s∣1+s.1^n.factorization s.1 ∧ orderOf (s.1:ZMod (g s))=2*s.2 ∧ 2*s.2∣g s-1) ∧
      (∀r∈(layers n m).image g, ((layers n m).filter (fun s => g s=r)).card ≤ n.factorization r) := by
  classical
  let L := layers n m
  have rows (s : Σ _ : ℕ, ℕ) (h:s∈L) :
      ∃r:ℕ, r∈recipients n m ∧ r.Prime ∧ r≠2 ∧ r∣1+s.1^n.factorization s.1 ∧
        orderOf (s.1:ZMod r)=2*s.2 ∧ 2*s.2∣r-1 := by
    obtain ⟨src,idx⟩ := mem_sigma.mp h
    obtain ⟨n2,sn⟩ := mem_erase.mp src
    have prime := Nat.prime_of_mem_primeFactors sn
    have odd := prime.odd_of_ne_two n2
    obtain ⟨di,db,md,rem⟩ := mem_filter.mp idx
    obtain ⟨dd,ep⟩ := Nat.mem_divisors.mp di
    obtain ⟨r,rp,r2,dvd,ord⟩ := SquareOddPrimitive.primitive_odd_shift
      (z:=s.1) (by have := prime.two_le; omega) odd db
    have divides : r ∣ 1+s.1^n.factorization s.1 := by
      rw [add_comm,←Nat.mul_div_cancel' dd,pow_mul]
      exact dvd.trans (by simpa only [one_pow] using rem.nat_add_dvd_pow_add_pow (s.1^s.2) 1)
    have total := divides.trans (dvd_prod_of_mem (fun q => 1+q^n.factorization q) sn)
    rw [balance hn] at total
    have rn : r∣n := ((Nat.coprime_primes rp Nat.prime_two).mpr r2).dvd_of_dvd_mul_left total
    have unit : (s.1:ZMod r)≠0 := by
      intro zero
      have same := (Nat.prime_dvd_prime_iff_eq rp prime).mp ((ZMod.natCast_eq_zero_iff _ _).mp zero)
      have rootD := dvd_pow (dvd_refl r) (show s.2≠0 by omega)
      rw [←same] at dvd
      exact rp.not_dvd_one (by simpa using Nat.dvd_sub dvd rootD)
    let : Fact r.Prime := ⟨rp⟩
    have period := ZMod.orderOf_dvd_card_sub_one unit
    rw [ord] at period
    exact ⟨r,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩,
      (Nat.mul_dvd_mul_left 2 md).trans period⟩,rp,r2,divides,ord,period⟩
  let g (s : Σ _ : ℕ, ℕ) := if h:s∈L then (rows s h).choose else 0
  have info (s : Σ _ : ℕ, ℕ) (h:s∈L) := (rows s h).choose_spec
  have ok (s : Σ _ : ℕ, ℕ) (h:s∈L) :
      g s∈recipients n m ∧ (g s).Prime ∧ g s≠2 ∧ g s∣1+s.1^n.factorization s.1 ∧
      orderOf (s.1:ZMod (g s))=2*s.2 ∧ 2*s.2∣g s-1 := by
    rw [show g s = (rows s h).choose by exact dif_pos h]
    exact info s h
  refine ⟨g,ok,?_⟩
  intro r hr
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
  let r := g u
  let W := L.filter (fun s => g s=r)
  let S := W.image Sigma.fst
  have source : S⊆n.primeFactors := by
    intro q h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact mem_of_mem_erase ((mem_sigma.mp (mem_filter.mp hs).1).1)
  have key (s : Σ _ : ℕ, ℕ) (h:s∈W) : orderOf (s.1:ZMod r)=2*s.2 := by
    obtain ⟨sl,eq⟩ := mem_filter.mp h
    exact eq ▸ (ok s sl).2.2.2.2.1
  have inj : Set.InjOn (fun s : Σ _ : ℕ, ℕ => s.1) (↑W : Set (Σ _ : ℕ, ℕ)) := by
    intro s hs t ht fst
    change s.1 = t.1 at fst
    have eq := key s hs
    rw [fst,key t ht] at eq
    obtain ⟨a,b⟩ := s
    obtain ⟨c,d⟩ := t
    simp only [Sigma.mk.injEq,heq_eq_eq] at *
    exact ⟨fst,by omega⟩
  have pd : r^S.card ∣ ∏q∈S,(1+q^n.factorization q) := by
    rw [←prod_const]
    apply prod_dvd_prod_of_dvd
    intro q h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨hl,eq⟩ := mem_filter.mp hs
    exact eq ▸ (ok s hl).2.2.2.1
  have whole := pd.trans (prod_dvd_prod_of_subset _ _ _ source)
  rw [balance hn] at whole
  have rp := (ok u hu).2.1
  have c := (Nat.coprime_primes rp Nat.prime_two).mpr (ok u hu).2.2.1
  have count := (rp.pow_dvd_iff_le_factorization hn.2.ne').mp ((c.pow_left S.card).dvd_of_dvd_mul_left whole)
  change W.card ≤ n.factorization r
  simpa only [S,card_image_of_injOn inj] using count

theorem bounds {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (m:ℕ) :
    (layers n m).card ≤ ∑r∈recipients n m,n.factorization r ∧
    ∏s∈layers n m,(2*s.2+1) ≤ ∏r∈recipients n m,r^n.factorization r := by
  classical
  obtain ⟨g,rows,caps⟩ := packed hn m
  let L := layers n m
  let R := recipients n m
  have sub : L.image g⊆R := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    exact (rows s hs).1
  constructor
  · calc
      L.card = ∑r∈L.image g,(L.filter (fun s => g s=r)).card := card_eq_sum_card_image g L
      _ ≤ ∑r∈L.image g,n.factorization r := sum_le_sum caps
      _ ≤ _ := sum_le_sum_of_subset sub
  · calc
      _ ≤ ∏s∈L,g s := by
        apply prod_le_prod'
        intro s hs
        have rp := (rows s hs).2.1.two_le
        have size := Nat.le_of_dvd (by omega : 0<g s-1) (rows s hs).2.2.2.2.2
        omega
      _ = ∏r∈L.image g,r^(L.filter (fun s => g s=r)).card := by
        simp_rw [←prod_const]
        exact (prod_fiberwise_of_maps_to' (fun s hs => mem_image_of_mem g hs) id).symm
      _ ≤ ∏r∈L.image g,r^n.factorization r := by
        apply prod_le_prod'
        intro r hr
        have pr := Nat.prime_of_mem_primeFactors (mem_filter.mp (sub hr)).1
        exact Nat.pow_le_pow_right pr.pos (caps r hr)
      _ ≤ _ := prod_le_prod_of_subset_of_one_le' sub (fun r hr _ =>
        one_le_pow₀ (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).one_le)

#print axioms packed
#print axioms bounds
end SquareDivisorPacking

/- Product divisibility, shared sources and the complement of a square divisor. -/
namespace SquareDivisorPacking
open Finset

/-- All the order divisors divide the indicated product simultaneously,
including the multiplicities of coincident recipients. -/
theorem order_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (m : ℕ) :
    (∏ s ∈ layers n m, 2*s.2) ∣ ∏ r ∈ recipients n m, (r-1)^n.factorization r := by
  classical
  obtain ⟨g,rows,caps⟩ := packed hn m
  let L := layers n m
  have sub : L.image g ⊆ recipients n m := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    exact (rows s hs).1
  calc
    _ ∣ ∏ s ∈ L, (g s-1) := prod_dvd_prod_of_dvd _ _ (fun s hs => (rows s hs).2.2.2.2.2)
    _ = ∏ r ∈ L.image g, (r-1)^(L.filter (fun s => g s=r)).card := by
      simp_rw [←prod_const]
      exact (prod_fiberwise_of_maps_to' (fun s hs => mem_image_of_mem g hs) (fun r => r-1)).symm
    _ ∣ ∏ r ∈ L.image g, (r-1)^n.factorization r :=
      prod_dvd_prod_of_dvd _ _ (fun r hr => pow_dvd_pow _ (caps r hr))
    _ ∣ _ := prod_dvd_prod_of_subset _ _ _ sub

/-- An excess of layers yields a repeated prime strictly above 2m,
supplied by two different odd prime powers. -/
theorem excess_collision {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (excess : (recipients n m).card < (layers n m).card) :
    ∃ r ∈ recipients n m, 2*m < r ∧ r^2 ∣ n ∧
      ∃ q ∈ n.primeFactors.erase 2, ∃ t ∈ n.primeFactors.erase 2,
        q ≠ t ∧ r ∣ 1+q^n.factorization q ∧ r ∣ 1+t^n.factorization t := by
  classical
  obtain ⟨g,rows,caps⟩ := packed hn m
  let L := layers n m
  let R := recipients n m
  have sub : L.image g ⊆ R := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    exact (rows s hs).1
  have more : (L.image g).card < L.card := lt_of_le_of_lt (card_le_card sub) excess
  obtain ⟨s,hs,t,ht,ne,same⟩ := exists_ne_map_eq_of_card_image_lt more
  let r := g s
  have sr := rows s hs
  have tr := rows t ht
  have different : s.1 ≠ t.1 := by
    intro h
    have se := sr.2.2.2.2.1
    have te := tr.2.2.2.2.1
    rw [same,h,te] at se
    obtain ⟨a,b⟩ := s
    obtain ⟨c,d⟩ := t
    apply ne
    change a=c at h
    change 2*d=2*b at se
    have bd : b=d := by omega
    cases h
    cases bd
    rfl
  let F := L.filter (fun x => g x = r)
  have two : 2 ≤ F.card := Finset.one_lt_card.mpr ⟨s,mem_filter.mpr ⟨hs,rfl⟩,
    t,mem_filter.mpr ⟨ht,same.symm⟩,ne⟩
  have powDiv := (sr.2.1.pow_dvd_iff_le_factorization hn.2.ne').mpr
    (two.trans (caps r (mem_image_of_mem g hs)))
  have big : 2*m≤g s-1 := Nat.le_of_dvd (by have := sr.2.1.two_le; omega)
    (mem_filter.mp sr.1).2
  exact ⟨r,sr.1,by change 2*m<g s; have := sr.2.1.two_le; omega,powDiv,s.1,(mem_sigma.mp hs).1,
    t.1,(mem_sigma.mp ht).1,different,sr.2.2.2.1,by change g s ∣ _; rw [same]; exact tr.2.2.2.1⟩

/-- An observed ramified prime cannot consume any prime-power factor in
its own congruence class 1 modulo 2p. The two costs therefore multiply. -/
theorem square_budget {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (odd : p ≠ 2) (hq : q ∈ n.primeFactors)
    (square : p^2 ∣ 1+q^n.factorization q) :
    p^2 * (∏ r ∈ recipients n p, r^n.factorization r) ∣ n ∧
    p^2 * (∏ s ∈ layers n p, (2*s.2+1)) ≤ n := by
  classical
  let R := recipients n p
  have whole := square.trans (dvd_prod_of_mem (fun t => 1+t^n.factorization t) hq)
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne',
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2] at whole
  have psq : p^2 ∣ n := (((Nat.coprime_primes hp Nat.prime_two).mpr odd).pow_left 2).dvd_of_dvd_mul_left whole
  have pn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,
    (dvd_pow_self p (by decide : 2≠0)).trans psq,hn.2.ne'⟩
  have outside : p ∉ R := by
    intro h
    have small : 2*p≤p-1 := Nat.le_of_dvd (by have := hp.two_le; omega) (mem_filter.mp h).2
    have := hp.two_le
    omega
  have sub : insert p R ⊆ n.primeFactors :=
    insert_subset pn (fun r h => (mem_filter.mp h).1)
  have d : p^2 * (∏ r ∈ R,r^n.factorization r) ∣ n := by
    calc
      _ ∣ p^n.factorization p * (∏ r ∈ R,r^n.factorization r) :=
        mul_dvd_mul_right (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization hn.2.ne').mp psq)) _
      _ = ∏ r ∈ insert p R,r^n.factorization r := by rw [prod_insert outside]
      _ ∣ ∏ r ∈ n.primeFactors,r^n.factorization r := prod_dvd_prod_of_subset _ _ _ sub
      _ = n := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  exact ⟨d,(Nat.mul_le_mul_left _ (bounds hn p).2).trans (Nat.le_of_dvd hn.2 d)⟩

#print axioms order_product
#print axioms excess_collision
#print axioms square_budget
end SquareDivisorPacking

/- Count the indices at a ramified prime-power threshold. -/
namespace SquareDivisorPacking
open Finset

/-- The odd quotient condition keeps the whole power of two in every index.
The remaining choices are exactly the divisors of the indicated odd cofactor. -/
theorem index_set {a m u : ℕ} (hm : 2 ≤ m) (om : Odd m) (ou : Odd u) :
    indices (2^a*m*u) m = u.divisors.image (fun c => (2^a*m)*c) := by
  classical
  let b := 2^a*m
  have bp : 0<b := Nat.mul_pos (pow_pos (by decide) _) (by omega)
  have up : u≠0 := by rintro rfl; exact (by decide : ¬Odd (0:ℕ)) ou
  have mb : m∣b := dvd_mul_left _ _
  ext d
  constructor
  · intro h
    obtain ⟨dd,_,md,od⟩ := mem_filter.mp h
    obtain ⟨de,_⟩ := Nat.mem_divisors.mp dd
    have prod : d*((b*u)/d)=b*u := Nat.mul_div_cancel' de
    have tw : 2^a ∣ d := by
      apply (od.coprime_two_left.pow_left a).dvd_of_dvd_mul_right
      rw [prod]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    obtain ⟨c,hc⟩ := (om.coprime_two_left.pow_left a).mul_dvd_of_dvd_of_dvd tw md
    change d=b*c at hc
    refine mem_image.mpr ⟨c,Nat.mem_divisors.mpr ⟨?_,up⟩,hc.symm⟩
    rw [hc] at de
    exact Nat.dvd_of_mul_dvd_mul_left bp de
  · intro h
    obtain ⟨c,dc,rfl⟩ := mem_image.mp h
    obtain ⟨cu,_⟩ := Nat.mem_divisors.mp dc
    have cp := Nat.pos_of_dvd_of_pos cu (Nat.pos_of_ne_zero up)
    have b2 : m≤b := Nat.le_of_dvd bp mb
    have d2 : b≤b*c := Nat.le_of_dvd (Nat.mul_pos bp cp) (dvd_mul_right _ _)
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left b cu,
      (Nat.mul_pos bp (Nat.pos_of_ne_zero up)).ne'⟩,hm.trans (b2.trans d2),mb.trans (dvd_mul_right _ _),?_⟩
    change Odd ((b*u)/(b*c))
    rw [Nat.mul_div_mul_left _ _ bp]
    have mprod := Nat.mul_div_cancel' cu
    have oddmul : Odd (c*(u/c)) := by rwa [mprod]
    exact (Nat.odd_mul.mp oddmul).2

theorem ramified_count {p a h t v : ℕ} (hp : p.Prime) (hodd : p≠2) (hh : 1≤h)
    (ov : Odd v) (cv : p.Coprime v) :
    (indices (2^a*p^h*(p^t*v)) (p^h)).card = (t+1)*v.divisors.card := by
  classical
  have po := hp.odd_of_ne_two hodd
  have ph : 2≤p^h := hp.two_le.trans (Nat.le_self_pow (by omega) _)
  rw [index_set ph po.pow (po.pow.mul ov),card_image_of_injective]
  · rw [(cv.pow_left t).card_divisors_mul,Nat.divisors_prime_pow hp,card_map,card_range]
  · intro x y eq
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^a*p^h) eq

#print axioms index_set
#print axioms ramified_count
end SquareDivisorPacking
