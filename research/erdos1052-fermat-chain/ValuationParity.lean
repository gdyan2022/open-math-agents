import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1
import Mathlib

/-! Parity of valuation supplies to repeated primes congruent to two modulo
three. Includes an external supplier congruent to seven modulo twelve and
the paired-contribution law for Fermat roots when there are two recipients.
Fermat congruences follow @proxical; the valuation balances are due to the
authors of the parent reductions. -/

namespace FermatOddSources
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

def shift (n u : ℕ) := 1+u^n.factorization u

theorem total {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏u∈n.primeFactors,shift n u)=2*n :=
  (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.2.ne').symm.trans
    (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).2

theorem member {n u t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (mu:u∈n.primeFactors)
    (tp:t.Prime) (nt:t≠2) (dt:t∣shift n u) : t∈n.primeFactors.erase 2 := by
  have h := dt.trans (dvd_prod_of_mem (shift n) mu)
  rw [total hn] at h
  exact mem_erase.mpr ⟨nt,Nat.mem_primeFactors.mpr ⟨tp,(tp.dvd_mul.mp h).resolve_left
    (fun d => nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp d)),hn.2.ne'⟩⟩

theorem unique {n t u v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (tp:t.Prime) (nt:t≠2)
    (one:n.factorization t=1) (mu:u∈n.primeFactors) (mv:v∈n.primeFactors)
    (du:t∣shift n u) (dv:t∣shift n v) : u=v := by
  by_contra ne
  have sub : ({u,v}:Finset ℕ)⊆n.primeFactors := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> assumption
  have h := prod_dvd_prod_of_subset _ _ (shift n) sub
  rw [prod_pair ne,total hn] at h
  have dt : t^2∣2*n := by rw [pow_two]; exact (mul_dvd_mul du dv).trans h
  have dn := (((Nat.coprime_primes tp Nat.prime_two).mpr nt).pow_left 2).dvd_of_dvd_mul_left dt
  have large := (tp.pow_dvd_iff_le_factorization hn.2.ne').mp dn
  omega

end FermatOddSources

namespace FermatMinorityFork
open Finset FermatOddSources
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

def Sparse (n z : ℕ) : Prop :=
  ∀t∈n.primeFactors.erase 2,t≠z → t%3=2 → n.factorization t=1

theorem sparse_of_support {n z : ℕ} {S : Finset ℕ}
    (hS : ∀t,t∈S ↔ t.Prime ∧ t≠2 ∧ t^2∣n) (only : ∀t∈S,t%3=2 → t=z) :
    Sparse n z := by
  intro t mt ne rem
  have m := mem_of_mem_erase mt
  have tp := Nat.prime_of_mem_primeFactors m
  have n0 := (Nat.mem_primeFactors.mp m).2.2
  have pos := tp.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors m)
  by_contra! bad
  have high : 2≤n.factorization t := by omega
  have sq := (tp.pow_dvd_iff_le_factorization n0).mpr high
  exact ne (only t ((hS t).mpr ⟨tp,ne_of_mem_erase mt,sq⟩) rem)

end FermatMinorityFork

/- A small ordinary supplier of five excludes a Fermat divisor that
supplies five, whether or not that divisor is simple. The dyadic divisor
congruence is replayed from @proxical's #65729. The last nondivisibility
uses only reduction modulo 12289. -/

namespace FermatFiveTerminal
open Finset FermatOddSources

theorem identify {n u w W : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (five : n.factorization 5=1) (mu : u∈n.primeFactors.erase 2) (du : 5∣shift n u)
    (mw : w∈n.primeFactors.erase 2) (ew : n.factorization w=1)
    (dw : 5∣w+1) (bound : w < W) : u=w ∧ n.factorization u=1 ∧ u < W := by
  have d : 5∣shift n w := by simpa only [shift,ew,pow_one,Nat.add_comm 1] using dw
  have eq := unique h (by decide : Nat.Prime 5) (by decide) five
    (mem_of_mem_erase mu) (mem_of_mem_erase mw) du d
  exact ⟨eq,eq ▸ ew,eq ▸ bound⟩

theorem fermat_divisor {a k q : ℕ} (eq : a=2^k) (high : 1 < k)
    (qp : q.Prime) (dq : q∣2^a+1) : 4*a∣q-1 := by
  have fd : q∣Nat.fermatNumber k := by simpa only [Nat.fermatNumber,←eq] using dq
  obtain ⟨u,hu⟩ := Nat.fermat_primeFactors_one_lt k q high qp fd
  refine ⟨u,?_⟩
  rw [hu,Nat.add_sub_cancel,pow_add,←eq]
  ring

private theorem last_residue : ¬12289∣(2:ℕ)^1024+1 := by decide +kernel

private theorem first_index {w : ℕ} (lo : 2≤w) (hi : w < 47637)
    (five : 5∣w+1) (div : 12288∣w-1) : w=12289 := by omega

private theorem second_index {w : ℕ} (lo : 2≤w) (hi : w < 47637)
    (five : 5∣w+1) (div : 24576∣w-1) : False := by omega

theorem no_small_fermat {a w : ℕ} (ha : 1024≤a) (ord : ordCompl[2] a=1)
    (wp : w.Prime) (low : w < 47637) (rem : w%3=1) (five : 5∣w+1) :
    ¬w∣2^a+1 := by
  intro dw
  let k := a.factorization 2
  have eq : a=2^k := LTS1052S4E.power_two_exponent ord
  have h10 : 10≤k := by
    by_contra! bad
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show k≤9 by omega)
    rw [←eq] at le
    norm_num at le
    omega
  have d4 := fermat_divisor eq (by omega) wp dw
  have cop : Nat.Coprime 3 (4*a) := by
    rw [eq]
    exact (by decide : Nat.Coprime 3 4).mul_right ((by decide : Nat.Coprime 3 2).pow_right k)
  have d3 : 3∣w-1 := by omega
  have all : 12*a∣w-1 := by simpa only [←Nat.mul_assoc] using cop.mul_dvd_of_dvd_of_dvd d3 d4
  have pos := wp.two_le
  have lim := Nat.le_of_dvd (show 0 < w-1 by omega) all
  have h12 : k < 12 := by
    by_contra! bad
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    change 2^12≤2^k at le
    rw [←eq] at le
    norm_num at le
    omega
  have opts : k=10 ∨ k=11 := by omega
  rcases opts with h|h
  · rw [h] at eq
    norm_num at eq
    rw [eq] at all dw
    have ww : w=12289 := first_index pos low five all
    exact last_residue (ww ▸ dw)
  · rw [h] at eq
    norm_num at eq
    rw [eq] at all
    exact second_index pos low five all

end FermatFiveTerminal

/- The unique ordinary supplier of five cannot also supply the repeated
Fermat divisor. The signs modulo three then force the exact parity of
the dyadic valuation of every component contributing an odd valuation
to that divisor. -/

namespace FermatOddShape
open Finset FermatOddSources FermatMinorityFork
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

private theorem pow_sign {t v : ℕ} (rem : t%3=2) (odd : Odd v) : t^v≡2 [MOD 3] := by
  have sq : t^2≡1 [MOD 3] := by change t^2%3=1%3; rw [Nat.pow_mod,rem]
  obtain ⟨k,rfl⟩ := odd
  rw [pow_succ,pow_mul]
  simpa using (sq.pow k).mul (show t≡2 [MOD 3] from rem)

theorem third_factor {C z : ℕ} (C0 : C≠0) (Cr : C%3=2)
    (zp : z.Prime) (z2 : z≠2) (zr : z%3=2) (cz : Odd (C.factorization z))
    (cb : Odd (C.factorization 2)) :
    ∃t,t.Prime ∧ t≠2 ∧ t≠z ∧ t%3=2 ∧ t∣C := by
  let c := C.factorization z
  let D := C/z^c
  have dec := Nat.ordProj_mul_ordCompl_eq_self C z
  change z^c*D=C at dec
  have D0 : D≠0 := by intro h; rw [h,mul_zero] at dec; exact C0 dec.symm
  have nz : ¬z∣D := Nat.not_dvd_ordCompl zp C0
  have no : ¬2∣z^c := ((zp.odd_of_ne_two z2).pow (n:=c)).not_two_dvd_nat
  have vz : (z^c).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd no
  have v : D.factorization 2=C.factorization 2 := by
    calc D.factorization 2=(z^c*D).factorization 2 := by
           rw [Nat.factorization_mul (pow_ne_zero _ zp.ne_zero) D0,Finsupp.add_apply,vz,zero_add]
         _=C.factorization 2 := congrArg (fun j : ℕ=>j.factorization 2) dec
  let b := D.factorization 2
  let H := D/2^b
  have dec2 := Nat.ordProj_mul_ordCompl_eq_self D 2
  change 2^b*H=D at dec2
  have no2 : ¬2∣H := Nat.not_dvd_ordCompl Nat.prime_two D0
  have bo : Odd b := by change Odd (D.factorization 2); rwa [v]
  have signs := ((pow_sign zr cz).mul (pow_sign (t:=2) (by decide) bo)).trans
    (show 2*2≡1 [MOD 3] by decide)
  have all := signs.mul_right H
  change (z^c*2^b*H)%3=(1*H)%3 at all
  rw [mul_assoc,dec2,dec,one_mul] at all
  obtain ⟨t,tp,dh,tr⟩ := exists_prime_mod3 H (all.symm.trans Cr)
  have dd : t∣D := dec2 ▸ dh.mul_left _
  exact ⟨t,tp,fun e => no2 (e ▸ dh),fun e => nz (e ▸ dd),tr,dec ▸ dd.mul_left _⟩

private theorem index_ten {a : ℕ} (ha : 1024≤a) (ord : ordCompl[2] a=1) :
    10≤a.factorization 2 := by
  have eq := LTS1052S4E.power_two_exponent ord
  by_contra! bad
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show a.factorization 2≤9 by omega)
  rw [←eq] at le
  norm_num at le
  omega

private theorem greater {a z : ℕ} (ha : 1024≤a) (ord : ordCompl[2] a=1)
    (zp : z.Prime) (dz : z∣2^a+1) : 4763 < z := by
  have eq := LTS1052S4E.power_two_exponent ord
  have ten := index_ten ha ord
  have da : 1024∣a := by
    have hh := pow_dvd_pow (2:ℕ) ten
    rwa [←eq] at hh
  have dz4 := FermatFiveTerminal.fermat_divisor eq (by omega) zp dz
  have div : 4096∣z-1 := (Nat.mul_dvd_mul_left 4 da).trans dz4
  have pos := zp.two_le
  by_contra! low
  have exactz : z=4097 := by omega
  have factor : 17∣z := by rw [exactz]; decide
  have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) zp).mp factor
  omega

private theorem shape {u e : ℕ} (ou : Odd u) (four : 4∣1+u^e) :
    u%4=3 ∧ Odd e := by
  have uodd := Nat.odd_iff.mp ou
  have rem : u%4=3 := by
    by_contra no
    have m : u≡1 [MOD 4] := by change u%4=1%4; omega
    have p := m.pow e
    simp only [one_pow] at p
    change u^e%4=1%4 at p
    omega
  refine ⟨rem,?_⟩
  apply Nat.not_even_iff_odd.mp
  rintro ⟨k,hk⟩
  have sq : u^2≡1 [MOD 4] := by change u^2%4=1%4; rw [Nat.pow_mod,rem]
  have ps := sq.pow k
  rw [one_pow,←pow_mul] at ps
  have eq : e=2*k := by omega
  rw [←eq] at ps
  change u^e%4=1%4 at ps
  omega

theorem all {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 1024≤padicValNat 2 n) (ord : ordCompl[2] (padicValNat 2 n)=1)
    (zp : z.Prime) (z24 : z%24=17) (seed : z∣2^padicValNat 2 n+1)
    (sp : Sparse n z) (five : n.factorization 5=1) (three : n.factorization 3=1)
    (exclusive : ∀r∈n.primeFactors,3∣shift n r → r=5)
    (supplier : ∃w∈n.primeFactors.erase 2,n.factorization w=1 ∧ 5∣w+1 ∧ w < 47637) :
    ∀u∈n.primeFactors.erase 2,Odd ((shift n u).factorization z) →
      Even ((shift n u).factorization 2) ∧ u%4=3 ∧ Odd (n.factorization u) ∧
      ¬u∣2^padicValNat 2 n+1 := by
  have zlo := greater ha ord zp seed
  obtain ⟨w,mw,ew,dw,low⟩ := supplier
  intro u mu odd
  have m := mem_of_mem_erase mu
  have up := Nat.prime_of_mem_primeFactors m
  have ou := up.odd_of_ne_two (ne_of_mem_erase mu)
  let C := shift n u
  have C0 : C≠0 := by change 1+u^n.factorization u≠0; positivity
  have dz : z∣C := by
    by_contra no
    exact odd.pos.ne' (Nat.factorization_eq_zero_of_not_dvd no)
  have not5 : ¬5∣C := by
    intro d
    have id := (FermatFiveTerminal.identify h five mu d mw ew dw low).1
    have eq : C=w+1 := by change 1+u^n.factorization u=w+1; rw [id,ew,pow_one,add_comm]
    rw [eq] at dz
    have odd5 : Odd (5*z) := (by decide : Odd 5).mul (zp.odd_of_ne_two (by omega))
    have comb : 5*z∣w+1 := ((Nat.coprime_primes (by decide : Nat.Prime 5) zp).mpr
      (by omega)).mul_dvd_of_dvd_of_dvd dw dz
    have weven : 2∣w+1 := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase mw)).odd_of_ne_two
      (ne_of_mem_erase mw) |>.add_one.two_dvd
    have both := (Nat.coprime_two_left.mpr odd5).mul_dvd_of_dvd_of_dvd weven comb
    have big := Nat.le_of_dvd (by omega : 0 < w+1) both
    omega
  have u5 : u≠5 := by
    rintro rfl
    have eq : C=6 := by change 1+5^n.factorization 5=6; rw [five,pow_one]
    have := Nat.le_of_dvd (by decide : 0 < 6) (eq ▸ dz : z∣6)
    omega
  have u3 : u≠3 := by
    rintro rfl
    have eq : C=4 := by change 1+3^n.factorization 3=4; rw [three,pow_one]
    have := Nat.le_of_dvd (by decide : 0 < 4) (eq ▸ dz : z∣4)
    omega
  have not3 : ¬3∣C := fun d => u5 (exclusive u m d)
  have nup : ¬3∣u^n.factorization u := fun d => u3
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three up).mp (Nat.prime_three.dvd_of_dvd_pow d)).symm
  have rem : C%3=2 := by change ¬3∣1+u^n.factorization u at not3; dsimp [C,shift]; omega
  have even : Even (C.factorization 2) := by
    by_contra bad
    obtain ⟨t,tp,t2,tz,tr,td⟩ := third_factor C0 rem zp (by omega) (by omega) odd
      (Nat.not_even_iff_odd.mp bad)
    have mt := member h m tp t2 td
    have et := sp t mt tz tr
    have pay : 3∣shift n t := by rw [shift,et,pow_one]; omega
    exact not5 ((exclusive t (mem_of_mem_erase mt) pay) ▸ td)
  have C2 : 2∣C := by
    change 2∣1+u^n.factorization u
    rw [add_comm]
    exact (show Odd (u^n.factorization u) from ou.pow).add_one.two_dvd
  have pos := Nat.prime_two.factorization_pos_of_dvd C0 C2
  have four : 4∣C := (Nat.prime_two.pow_dvd_iff_le_factorization C0).mpr
    (show 2≤C.factorization 2 by obtain ⟨j,hj⟩ := even; omega)
  obtain ⟨r,oe⟩ := shape ou four
  refine ⟨even,r,oe,?_⟩
  intro du
  have eq := LTS1052S4E.power_two_exponent ord
  have k := index_ten ha ord
  have div := FermatFiveTerminal.fermat_divisor eq (by omega) up du
  have div4 : 4∣u-1 := (dvd_mul_right 4 _).trans div
  omega

end FermatOddShape

/- Parity of the total valuations received by a set of exceptional primes.
Unlike a single-root budget, this test also applies when an arbitrary number
of repeated primes have residue two modulo three. -/
namespace FermatCollective
open Finset FermatOddSources

def mass (T : Finset ℕ) (x : ℕ) := ∑ t∈T, x.factorization t

private theorem prime_product {P : Finset ℕ} {x : ℕ} (nx : x≠0) (cover : x.primeFactors ⊆ P) :
    x = ∏ p∈P, p^x.factorization p := by
  apply (Nat.prod_primeFactors_pow_factorization nx).trans
  apply Finset.prod_subset cover
  intro i _ no
  rw [show x.factorization i=0 from Finsupp.notMem_support_iff.mp no, pow_zero]

theorem sign {P : Finset ℕ} {x : ℕ} (nx : x≠0) (no3 : ¬3∣x) (cover : x.primeFactors ⊆ P) :
    x ≡ 2 ^ mass (P.filter (fun p=>p%3=2)) x [MOD 3] := by
  have fac := prime_product nx cover
  have all : (∏p∈P,p^x.factorization p) ≡
      (∏p∈P, 2^(if p%3=2 then x.factorization p else 0)) [MOD 3] := by
    apply Nat.ModEq.prod
    intro p hp
    by_cases m : p∈x.primeFactors
    · have dv := Nat.dvd_of_mem_primeFactors m
      have np : ¬3∣p := fun d => no3 (d.trans dv)
      by_cases rem : p%3=2
      · simpa [rem] using (show p≡2 [MOD 3] from rem).pow (x.factorization p)
      · have h : p≡1 [MOD 3] := by change p%3=1%3; omega
        simpa [rem] using h.pow (x.factorization p)
    · simp [show x.factorization p=0 from Finsupp.notMem_support_iff.mp m] <;> rfl
  rw [Finset.prod_pow_eq_pow_sum, ←fac] at all
  simpa only [mass,Finset.sum_filter] using all

theorem odd_of_two {T : Finset ℕ} {x : ℕ} (eq : x ≡ 2^mass T x [MOD 3]) (hx : x%3=2) :
    Odd (mass T x) := by
  by_contra no
  obtain ⟨j,ej⟩ := Nat.not_odd_iff_even.mp no
  have pow1 : 2^(mass T x)≡1 [MOD 3] := by
    rw [ej,←two_mul,pow_mul]
    simpa using (show 2^2≡1 [MOD 3] by decide).pow j
  have b := eq.trans pow1
  change x%3=1%3 at b
  omega

/-- At least one odd component has odd *total* contribution to this set
when the seed contributes an odd total and all recipient exponents are even. -/
theorem odd_payer {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    {T : Finset ℕ} (props : ∀t∈T, t.Prime ∧ t≠2 ∧ Even (n.factorization t))
    (seed : Odd (mass T (2^padicValNat 2 n+1))) :
    ∃u∈n.primeFactors.erase 2, Odd (mass T (shift n u)) := by
  have even : Even (mass T n) := Finset.even_sum _ (fun t ht => (props t ht).2.2)
  have bal : mass T n = mass T (2^padicValNat 2 n+1) +
      ∑u∈n.primeFactors.erase 2, mass T (shift n u) := by
    unfold mass
    rw [Finset.sum_comm (s:=n.primeFactors.erase 2) (t:=T), ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    exact LTS1052S4E.source_budget hn two (props t ht).1 (props t ht).2.1
  have os : Odd (∑u∈n.primeFactors.erase 2,mass T (shift n u)) := by
    obtain ⟨j,hj⟩ := even
    obtain ⟨i,hi⟩ := seed
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨u,hu⟩ := Finset.card_pos.mp ((Finset.odd_sum_iff_odd_card_odd _).mp os).pos
  exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
/-- The odd residue-two primes other than five. In the sparse setting all
these primes have even exponent. -/
def recipients (n : ℕ) := ((n.primeFactors.filter (fun p=>p%3=2)).erase 2).erase 5

theorem decompose {n x : ℕ} (two : 2∈n.primeFactors) (five : 5∈n.primeFactors) :
    mass (n.primeFactors.filter (fun p=>p%3=2)) x =
    mass (recipients n) x + x.factorization 2 + x.factorization 5 := by
  let T := n.primeFactors.filter (fun p=>p%3=2)
  have m2 : 2∈T := mem_filter.mpr ⟨two,by decide⟩
  have m5 : 5∈T.erase 2 := mem_erase.mpr ⟨by decide,mem_filter.mpr ⟨five,by decide⟩⟩
  have h2 := Finset.sum_erase_add T (fun p=>x.factorization p) m2
  have h5 := Finset.sum_erase_add (T.erase 2) (fun p=>x.factorization p) m5
  change (∑p∈T,x.factorization p)=(∑p∈(T.erase 2).erase 5,x.factorization p)+
    x.factorization 2+x.factorization 5
  omega

private theorem covers {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∈n.primeFactors)
    (mu : u∈n.primeFactors) : (shift n u).primeFactors ⊆ n.primeFactors := by
  intro r mr
  by_cases is2 : r=2
  · exact is2 ▸ two
  exact mem_of_mem_erase (member hn mu (Nat.prime_of_mem_primeFactors mr) is2
    (Nat.dvd_of_mem_primeFactors mr))

theorem seed_mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∈n.primeFactors)
    (five : 5∈n.primeFactors) (res : (shift n 2)%3=2)
    (no2 : ¬2∣shift n 2) (no5 : ¬5∣shift n 2) : Odd (mass (recipients n) (shift n 2)) := by
  have pos : shift n 2≠0 := by unfold shift; positivity
  have s := odd_of_two (sign pos (by omega) (covers hn two two)) res
  rwa [decompose two five,Nat.factorization_eq_zero_of_not_dvd no2,
    Nat.factorization_eq_zero_of_not_dvd no5,add_zero,add_zero] at s

theorem seed_root_even {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∈n.primeFactors)
    (five : 5∈n.primeFactors) (mu : u∈n.primeFactors)
    (res : (shift n u)%3=2) (v2 : (shift n u).factorization 2=1)
    (no5 : ¬5∣shift n u) : Even (mass (recipients n) (shift n u)) := by
  have pos : shift n u≠0 := by unfold shift; positivity
  have s := odd_of_two (sign pos (by omega) (covers hn two mu)) res
  rw [decompose two five,v2,Nat.factorization_eq_zero_of_not_dvd no5,add_zero] at s
  exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp s)

end FermatCollective

/- A non-seed odd supplier exists even when the repeated support includes
many residue-two primes. The parity test is applied to all their valuations
at once. -/
namespace FermatAllDonors
open Finset FermatOddSources FermatCollective

private theorem two_in_seed {a : ℕ} (h : 4∣a) :
    (2^a+1)%3=2 ∧ ¬5∣2^a+1 := by
  obtain ⟨j,hj⟩ := h
  rw [hj,pow_mul]
  have b := (show (2:ℕ)^4≡1 [MOD 3] by decide).pow j
  have c := (show (2:ℕ)^4≡1 [MOD 5] by decide).pow j
  simp only [one_pow] at b c
  change (2^4)^j%3=1%3 at b
  change (2^4)^j%5=1%5 at c
  omega

private theorem even_recipient {n : ℕ}
    (unique : ∀r∈n.primeFactors, 3∣shift n r → r=5) :
    ∀t∈recipients n, t.Prime ∧ t≠2 ∧ Even (n.factorization t) := by
  intro t mt
  obtain ⟨n5,h⟩ := mem_erase.mp mt
  obtain ⟨n2,h⟩ := mem_erase.mp h
  obtain ⟨m,r⟩ := mem_filter.mp h
  refine ⟨Nat.prime_of_mem_primeFactors m,n2,?_⟩
  by_contra bad
  obtain ⟨j,e⟩ := Nat.not_even_iff_odd.mp bad
  have sq : t^2 ≡ 1 [MOD 3] := by change t^2%3=1%3; rw [Nat.pow_mod,r]
  have val : t^(n.factorization t)≡2 [MOD 3] := by
    rw [e,pow_succ,pow_mul]
    simpa using (sq.pow j).mul (show t≡2 [MOD 3] from r)
  change t^(n.factorization t)%3=2%3 at val
  exact n5 (unique t m (by unfold shift; omega))

theorem outside {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (high : 1024≤padicValNat 2 n) (four : 4∣padicValNat 2 n)
    (pure : ordCompl[2] (padicValNat 2 n)=1)
    (five : 5∈n.primeFactors) (simple : n.factorization 5=1)
    (unique : ∀r∈n.primeFactors, 3∣shift n r → r=5)
    (small : ∃w∈n.primeFactors.erase 2, n.factorization w=1 ∧
      5∣w+1 ∧ w<47637 ∧ w%3=1) :
    ∃u∈n.primeFactors.erase 2, ¬u∣2^padicValNat 2 n+1 ∧
      Odd (mass (recipients n) (shift n u)) ∧
      ∃t∈recipients n, Odd ((shift n u).factorization t) := by
  let a := padicValNat 2 n
  have v : n.factorization 2=a := Nat.factorization_def n Nat.prime_two
  have d2 : 2∣n := Nat.dvd_of_factorization_pos (p:=2) (by dsimp [a] at v; omega)
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d2,hn.2.ne'⟩
  have sf : shift n 2=2^a+1 := by simp only [shift,v,add_comm]
  obtain ⟨r3,n5⟩ := two_in_seed four
  have n2 : ¬2∣2^a+1 := by
    have pw : 2∣2^a := dvd_pow_self _ (by dsimp [a]; omega)
    omega
  have sm : Odd (mass (recipients n) (2^a+1)) := by
    rw [←sf]
    apply seed_mass hn m2 five <;> rwa [sf]
  obtain ⟨u,mu,odd⟩ := odd_payer hn d2 (even_recipient unique) sm
  have some := (Finset.odd_sum_iff_odd_card_odd _).mp odd
  obtain ⟨t,mt⟩ := Finset.card_pos.mp some.pos
  refine ⟨u,mu,?_,odd,t,(mem_filter.mp mt).1,(mem_filter.mp mt).2⟩
  intro du
  obtain ⟨w,mw,ew,dw,low,wr⟩ := small
  have nu5 : u≠5 := fun e=> n5 (e ▸ du)
  have nu3 : u≠3 := by rintro rfl; omega
  have m := mem_of_mem_erase mu
  have up := Nat.prime_of_mem_primeFactors m
  have no3 : ¬3∣shift n u := fun d=> nu5 (unique u m d)
  have no3pow : ¬3∣u^n.factorization u := fun d=> nu3
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three up).mp (Nat.prime_three.dvd_of_dvd_pow d)).symm
  have cm : (shift n u)%3=2 := by unfold shift at *; omega
  have nod5 : ¬5∣shift n u := by
    intro d
    obtain ⟨e,_,_⟩ := FermatFiveTerminal.identify hn simple mu d mw ew dw low
    exact FermatFiveTerminal.no_small_fermat high pure
      (Nat.prime_of_mem_primeFactors (mem_of_mem_erase mw)) low wr dw (e ▸ du)
  have eq := LTS1052S4E.power_two_exponent pure
  have hk : 1<(padicValNat 2 n).factorization 2 := by
    by_contra! h
    have le := Nat.pow_le_pow_right (by decide : 0<2) h
    rw [←eq] at le
    omega
  have all4 := FermatFiveTerminal.fermat_divisor eq hk up du
  have d4 : 4∣u-1 := (dvd_mul_right 4 _).trans all4
  have pos := up.two_le
  have pow1 := (show u≡1 [MOD 4] by change u%4=1%4; omega).pow (n.factorization u)
  simp only [one_pow] at pow1
  change u^n.factorization u%4=1%4 at pow1
  have C4 : (shift n u)%4=2 := by unfold shift; omega
  have C0 : shift n u≠0 := by unfold shift; positivity
  have v2 : (shift n u).factorization 2=1 := by
    have pd := Nat.prime_two.factorization_pos_of_dvd C0 (show 2∣shift n u by omega)
    have upper : ¬2≤(shift n u).factorization 2 := by
      intro he
      have dv := (Nat.prime_two.pow_dvd_iff_le_factorization C0).mpr he
      change 4∣shift n u at dv
      omega
    omega
  exact (Nat.not_odd_iff_even.mpr (seed_root_even hn m2 five m cm v2 nod5)) odd

end FermatAllDonors

/- A component that pays odd valuations at both two and the selected
Fermat divisor has an odd number of additional prime divisors that are
two modulo three and occur to odd powers. Every one of them is repeated
to an even exponent in the unitary perfect number. -/

namespace FermatPairedRoots
open Finset FermatOddSources

def targets (C : ℕ) : Finset ℕ := C.primeFactors.filter (fun t=>t%3=2 ∧ Odd (C.factorization t))

private theorem odd_power {t v : ℕ} (rem : t%3=2) (odd : Odd v) : t^v≡2 [MOD 3] := by
  have sq : t^2≡1 [MOD 3] := by change t^2%3=1%3; rw [Nat.pow_mod,rem]
  obtain ⟨k,rfl⟩ := odd
  rw [pow_succ,pow_mul]
  simpa using (sq.pow k).mul (show t≡2 [MOD 3] from rem)

private theorem even_power {t v : ℕ} (rem : t%3=2) (ev : Even v) : t^v≡1 [MOD 3] := by
  have sq : t^2≡1 [MOD 3] := by change t^2%3=1%3; rw [Nat.pow_mod,rem]
  obtain ⟨k,hk⟩ := ev
  rw [hk,←two_mul k,pow_mul]
  simpa using sq.pow k

theorem parity {C : ℕ} (Cr : C%3=2) : Odd (targets C).card := by
  classical
  have C0 : C≠0 := by omega
  let test := fun t : ℕ=>t%3=2 ∧ Odd (C.factorization t)
  have row : ∀t∈C.primeFactors,t^C.factorization t≡(if test t then 2 else 1) [MOD 3] := by
    intro t mt
    by_cases hit : test t
    · rw [if_pos hit]
      exact odd_power hit.1 hit.2
    rw [if_neg hit]
    by_cases rem : t%3=2
    · exact even_power rem (Nat.not_odd_iff_even.mp (fun odd => hit ⟨rem,odd⟩))
    have nt : ¬3∣t := fun d=>by have := d.trans (Nat.dvd_of_mem_primeFactors mt); omega
    have one : t≡1 [MOD 3] := by change t%3=1%3; omega
    simpa using one.pow (C.factorization t)
  have product := Nat.ModEq.prod row
  rw [←Nat.prod_primeFactors_pow_factorization C0,←Finset.prod_filter,Finset.prod_const] at product
  change C≡2^(targets C).card [MOD 3] at product
  apply Nat.not_even_iff_odd.mp
  intro ev
  have no := product.trans (even_power (by decide : 2%3=2) ev)
  change C%3=1%3 at no
  omega

def others (C z : ℕ) := ((targets C).erase 2).erase z

theorem remaining {C z : ℕ} (Cr : C%3=2) (zp : z.Prime) (z2 : z≠2) (zr : z%3=2)
    (cz : Odd (C.factorization z)) (cb : Odd (C.factorization 2)) :
    Odd (others C z).card := by
  have C0 : C≠0 := by omega
  have mb : 2∈targets C := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos cb.pos.ne',C0⟩,by decide,cb⟩
  have mz : z∈(targets C).erase 2 := mem_erase.mpr ⟨z2,mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨zp,Nat.dvd_of_factorization_pos cz.pos.ne',C0⟩,zr,cz⟩⟩
  have o := Nat.odd_iff.mp (parity Cr)
  have pos := Finset.card_pos.mpr ⟨z,mz⟩
  apply Nat.odd_iff.mpr
  dsimp only [others]
  rw [card_erase_of_mem mz,card_erase_of_mem mb]
  rw [card_erase_of_mem mb] at pos
  omega

private theorem index_ten {a : ℕ} (ha : 1024≤a) (ord : ordCompl[2] a=1) :
    10≤a.factorization 2 := by
  have eq := LTS1052S4E.power_two_exponent ord
  by_contra! bad
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show a.factorization 2≤9 by omega)
  rw [←eq] at le
  norm_num at le
  omega

private theorem greater {a z : ℕ} (ha : 1024≤a) (ord : ordCompl[2] a=1)
    (zp : z.Prime) (dz : z∣2^a+1) : 4763 < z := by
  have eq := LTS1052S4E.power_two_exponent ord
  have ten := index_ten ha ord
  have da : 1024∣a := by
    have hh := pow_dvd_pow (2:ℕ) ten
    rwa [←eq] at hh
  have dz4 := FermatFiveTerminal.fermat_divisor eq (by omega) zp dz
  have div : 4096∣z-1 := (Nat.mul_dvd_mul_left 4 da).trans dz4
  have pos := zp.two_le
  by_contra! low
  have exactz : z=4097 := by omega
  have factor : 17∣z := by rw [exactz]; decide
  have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) zp).mp factor
  omega


/-- The remaining odd targets form an odd-sized subset of the repeated primes.
Their exponents in the whole number are even, unlike their valuations in this component. -/
theorem paired {n z : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (support : ∀r,r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (ha : 1024≤padicValNat 2 n) (ord : ordCompl[2] (padicValNat 2 n)=1)
    (zp : z.Prime) (z24 : z%24=17) (seed : z∣2^padicValNat 2 n+1)
    (five : n.factorization 5=1) (three : n.factorization 3=1)
    (exclusive : ∀r∈n.primeFactors,3∣shift n r → r=5)
    (supplier : ∃w∈n.primeFactors.erase 2,n.factorization w=1 ∧ 5∣w+1 ∧ w < 47637) :
    ∀u∈n.primeFactors.erase 2,Odd ((shift n u).factorization z) →
      Odd ((shift n u).factorization 2) →
      let T := others (shift n u) z
      Odd T.card ∧ ∀t∈T,t∈S ∧ t≠z ∧ t%3=2 ∧ Even (n.factorization t) ∧
        t∣shift n u ∧ Odd ((shift n u).factorization t) := by
  have zlo := greater ha ord zp seed
  obtain ⟨w,mw,ew,dw,low⟩ := supplier
  intro u mu odd odd2
  have m := mem_of_mem_erase mu
  have up := Nat.prime_of_mem_primeFactors m
  let C := shift n u
  have dz : z∣C := by
    by_contra no
    exact odd.pos.ne' (Nat.factorization_eq_zero_of_not_dvd no)
  have not5 : ¬5∣C := by
    intro d
    have id := (FermatFiveTerminal.identify h five mu d mw ew dw low).1
    have eq : C=w+1 := by change 1+u^n.factorization u=w+1; rw [id,ew,pow_one,add_comm]
    rw [eq] at dz
    have odd5 : Odd (5*z) := (by decide : Odd 5).mul (zp.odd_of_ne_two (by omega))
    have comb : 5*z∣w+1 := ((Nat.coprime_primes (by decide : Nat.Prime 5) zp).mpr
      (by omega)).mul_dvd_of_dvd_of_dvd dw dz
    have weven : 2∣w+1 := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase mw)).odd_of_ne_two
      (ne_of_mem_erase mw) |>.add_one.two_dvd
    have both := (Nat.coprime_two_left.mpr odd5).mul_dvd_of_dvd_of_dvd weven comb
    have big := Nat.le_of_dvd (by omega : 0 < w+1) both
    omega
  have u5 : u≠5 := by
    rintro rfl
    have eq : C=6 := by change 1+5^n.factorization 5=6; rw [five,pow_one]
    have := Nat.le_of_dvd (by decide : 0 < 6) (eq ▸ dz : z∣6)
    omega
  have u3 : u≠3 := by
    rintro rfl
    have eq : C=4 := by change 1+3^n.factorization 3=4; rw [three,pow_one]
    have := Nat.le_of_dvd (by decide : 0 < 4) (eq ▸ dz : z∣4)
    omega
  have not3 : ¬3∣C := fun d => u5 (exclusive u m d)
  have nup : ¬3∣u^n.factorization u := fun d => u3
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three up).mp (Nat.prime_three.dvd_of_dvd_pow d)).symm
  have rem : C%3=2 := by change ¬3∣1+u^n.factorization u at not3; dsimp [C,shift]; omega
  refine ⟨remaining rem zp (by omega) (by omega) odd odd2,?_⟩
  intro t mt
  obtain ⟨tz,mrest⟩ := Finset.mem_erase.mp mt
  obtain ⟨t2,mat⟩ := Finset.mem_erase.mp mrest
  obtain ⟨mc,tr,oc⟩ := Finset.mem_filter.mp mat
  have tp := Nat.prime_of_mem_primeFactors mc
  have dt := Nat.dvd_of_mem_primeFactors mc
  have tm := member h m tp t2 dt
  have tn := Finset.mem_of_mem_erase tm
  have et : Even (n.factorization t) := by
    by_contra nope
    have sgn := odd_power tr (Nat.not_even_iff_odd.mp nope)
    change t^(n.factorization t)%3=2%3 at sgn
    have pay : 3∣shift n t := by dsimp [shift]; omega
    exact not5 ((exclusive t tn pay) ▸ dt)
  have positive := tp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors tn)
  have v : 2≤n.factorization t := by obtain ⟨k,hk⟩ := et; omega
  exact ⟨(support t).mpr ⟨tp,t2,(tp.pow_dvd_iff_le_factorization h.2.ne').mpr v⟩,tz,tr,et,dt,oc⟩

theorem witness {C z n : ℕ} {S : Finset ℕ}
    (row : Odd (others C z).card ∧ ∀t∈others C z,t∈S ∧ t≠z ∧ t%3=2 ∧
      Even (n.factorization t) ∧ t∣C ∧ Odd (C.factorization t)) :
    ∃t∈S,t≠z ∧ t%3=2 ∧ Even (n.factorization t) ∧ t∣C ∧ Odd (C.factorization t) := by
  obtain ⟨t,mt⟩ := card_pos.mp row.1.pos
  exact ⟨t,row.2 t mt⟩

theorem at_fermat {a u e : ℕ} (ha : 1024≤a) (ord : ordCompl[2] a=1)
    (up : u.Prime) (du : u∣2^a+1) : Odd ((1+u^e).factorization 2) := by
  have eq := LTS1052S4E.power_two_exponent ord
  have ten := index_ten ha ord
  have d := FermatFiveTerminal.fermat_divisor eq (by omega) up du
  have d4 : 4∣u-1 := (dvd_mul_right 4 _).trans d
  have pos := up.two_le
  have s : u≡1 [MOD 4] := by change u%4=1%4; omega
  have m := s.pow e
  rw [one_pow] at m
  change u^e%4=1%4 at m
  have nz : 1+u^e≠0 := by positivity
  have d2 : 2∣1+u^e := by omega
  have v := Nat.prime_two.factorization_pos_of_dvd nz d2
  have less : ¬2≤(1+u^e).factorization 2 := by
    intro high
    have d4' : 4∣1+u^e := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr high
    omega
  exact Nat.odd_iff.mpr (by omega)

end FermatPairedRoots

/- Internal odd valuations in the repeated residue-two support have
even degree and no self edges. Every Fermat divisor has even degree there
as well. For a two-prime support the two Fermat contributions have the
same parity, and every internal contribution is even. -/

namespace FermatInternalParity
open Finset FermatOddSources FermatPairedRoots

def repeated (S : Finset ℕ) := S.filter (fun t=>t%3=2)
def hits (S : Finset ℕ) (C : ℕ) := (repeated S).filter (fun t=>Odd (C.factorization t))

private theorem even_exp {n t : ℕ} (mt : t∈n.primeFactors) (tr : t%3=2) (no : t≠5)
    (exclusive : ∀r∈n.primeFactors,3∣shift n r → r=5) : Even (n.factorization t) := by
  by_contra bad
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp bad
  have sq : t^2≡1 [MOD 3] := by change t^2%3=1%3; rw [Nat.pow_mod,tr]
  have pow : t^(n.factorization t)≡2 [MOD 3] := by
    rw [hk,pow_succ,pow_mul]
    simpa using (sq.pow k).mul (show t≡2 [MOD 3] from tr)
  change t^(n.factorization t)%3=2%3 at pow
  exact no (exclusive t mt (by dsimp [shift]; omega))

theorem classify {n u : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (support : ∀r,r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (mu : u∈n.primeFactors)
    (exclusive : ∀r∈n.primeFactors,3∣shift n r → r=5) (no5 : ¬5∣shift n u) :
    (targets (shift n u)).erase 2=hits S (shift n u) := by
  let C := shift n u
  have C0 : C≠0 := by change 1+u^n.factorization u≠0; positivity
  ext t
  constructor
  · intro mt
    obtain ⟨t2,m⟩ := mem_erase.mp mt
    obtain ⟨mc,tr,oc⟩ := mem_filter.mp m
    have tp := Nat.prime_of_mem_primeFactors mc
    have dt := Nat.dvd_of_mem_primeFactors mc
    have tn := mem_of_mem_erase (member h mu tp t2 dt)
    have ev := even_exp tn tr (fun e=>no5 (e ▸ dt)) exclusive
    have pos := tp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors tn)
    have v : 2≤n.factorization t := by obtain ⟨k,hk⟩ := ev; omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(support t).mpr
      ⟨tp,t2,(tp.pow_dvd_iff_le_factorization h.2.ne').mpr v⟩,tr⟩,oc⟩
  · intro mt
    obtain ⟨mr,oc⟩ := mem_filter.mp mt
    obtain ⟨ms,tr⟩ := mem_filter.mp mr
    obtain ⟨tp,t2,_⟩ := (support t).mp ms
    exact mem_erase.mpr ⟨t2,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨tp,Nat.dvd_of_factorization_pos oc.pos.ne',C0⟩,tr,oc⟩⟩

private theorem even_row {C : ℕ} (rem : C%3=2) (o : Odd (C.factorization 2)) :
    Even ((targets C).erase 2).card := by
  have ocard := Nat.odd_iff.mp (parity rem)
  have m : 2∈targets C := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos o.pos.ne',by omega⟩,by decide,o⟩
  apply Nat.even_iff.mpr
  rw [card_erase_of_mem m]
  omega

theorem internal {n x : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (support : ∀r,r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (mx : x∈repeated S)
    (five : n.factorization 5=1) (exclusive : ∀r∈n.primeFactors,3∣shift n r → r=5)
    (sw : ∃w∈n.primeFactors.erase 2,n.factorization w=1 ∧ 5∣w+1) :
    Even (hits S (shift n x)).card ∧ hits S (shift n x)⊆(repeated S).erase x := by
  obtain ⟨mxS,xr⟩ := mem_filter.mp mx
  obtain ⟨xp,x2,xsq⟩ := (support x).mp mxS
  have ge := (xp.pow_dvd_iff_le_factorization h.2.ne').mp xsq
  have xm : x∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨xp,Nat.dvd_of_factorization_pos (show n.factorization x≠0 by omega),h.2.ne'⟩
  have x5 : x≠5 := by rintro rfl; omega
  obtain ⟨k,hk⟩ := even_exp xm xr x5 exclusive
  have eq : n.factorization x=2*k := by omega
  have sq3 : x^2≡1 [MOD 3] := by change x^2%3=1%3; rw [Nat.pow_mod,xr]
  have sq4 : x^2≡1 [MOD 4] := by
    have ox := Nat.odd_iff.mp (xp.odd_of_ne_two x2)
    have d : x%4=1 ∨ x%4=3 := by omega
    change x^2%4=1%4
    rcases d with d|d <;> rw [Nat.pow_mod,d]
  have m3 := sq3.pow k
  have m4 := sq4.pow k
  rw [one_pow,←pow_mul,←eq] at m3 m4
  change x^n.factorization x%3=1%3 at m3
  change x^n.factorization x%4=1%4 at m4
  have rem : (shift n x)%3=2 := by dsimp [shift]; omega
  have odd2 : Odd ((shift n x).factorization 2) := by
    have nz : shift n x≠0 := by dsimp [shift]; positivity
    have pos := Nat.prime_two.factorization_pos_of_dvd nz (by dsimp [shift]; omega)
    have cap : ¬2≤(shift n x).factorization 2 := by
      intro e
      have div : 4∣shift n x := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr e
      dsimp [shift] at div
      omega
    exact Nat.odd_iff.mpr (by omega)
  have no5 : ¬5∣shift n x := by
    intro d
    obtain ⟨w,mw,we,wd⟩ := sw
    have v : 5∣shift n w := by simpa only [shift,we,pow_one,Nat.add_comm 1] using wd
    have ex := unique h (by decide : Nat.Prime 5) (by decide) five xm (mem_of_mem_erase mw) d v
    rw [ex,we] at ge
    omega
  have clas := classify h support xm exclusive no5
  refine ⟨clas ▸ even_row rem odd2,?_⟩
  intro t mt
  have hit := mem_filter.mp mt
  refine mem_erase.mpr ⟨?_,hit.1⟩
  intro e
  subst t
  have ds : x∣shift n x := Nat.dvd_of_factorization_pos hit.2.pos.ne'
  have self : x∣x^n.factorization x := dvd_pow_self _ (by omega)
  exact xp.not_dvd_one ((Nat.dvd_add_left self).mp ds)

theorem three_of_internal {n x t : ℕ} {S : Finset ℕ} (mx : x∈repeated S) (mt : t∈repeated S)
    (odd : Odd ((shift n x).factorization t)) (row : Even (hits S (shift n x)).card ∧
      hits S (shift n x)⊆(repeated S).erase x) : 3≤(repeated S).card := by
  have m : t∈hits S (shift n x) := mem_filter.mpr ⟨mt,odd⟩
  have p := Finset.card_pos.mpr ⟨t,m⟩
  have le := Finset.card_le_card row.2
  rw [card_erase_of_mem mx] at le
  obtain ⟨k,hk⟩ := row.1
  omega

theorem fermat {n u : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (support : ∀r,r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (ha : 1024≤padicValNat 2 n) (ord : ordCompl[2] (padicValNat 2 n)=1)
    (five : n.factorization 5=1) (exclusive : ∀r∈n.primeFactors,3∣shift n r → r=5)
    (sw : ∃w∈n.primeFactors.erase 2,n.factorization w=1 ∧ 5∣w+1 ∧ ¬w∣2^padicValNat 2 n+1)
    (mu : u∈n.primeFactors.erase 2) (du : u∣2^padicValNat 2 n+1) :
    Even (hits S (shift n u)).card := by
  have m := mem_of_mem_erase mu
  have up := Nat.prime_of_mem_primeFactors m
  have eq := LTS1052S4E.power_two_exponent ord
  have high : 1 < (padicValNat 2 n).factorization 2 := by
    by_contra! low
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) low
    rw [←eq] at le
    omega
  have div := FermatFiveTerminal.fermat_divisor eq high up du
  have large := Nat.le_of_dvd (by have := up.two_le; omega : 0 < u-1) div
  have u3 : u≠3 := by omega
  have u5 : u≠5 := by omega
  have npow : ¬3∣u^n.factorization u := fun d=>u3
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three up).mp (Nat.prime_three.dvd_of_dvd_pow d)).symm
  have no3 : ¬3∣shift n u := fun d=>u5 (exclusive u m d)
  have rem : (shift n u)%3=2 := by dsimp [shift] at no3 ⊢; omega
  have no5 : ¬5∣shift n u := by
    intro d
    obtain ⟨w,mw,we,wd,away⟩ := sw
    have v : 5∣shift n w := by simpa only [shift,we,pow_one,Nat.add_comm 1] using wd
    have ex := unique h (by decide : Nat.Prime 5) (by decide) five m (mem_of_mem_erase mw) d v
    exact away (ex ▸ du)
  have clas := classify h support m exclusive no5
  rw [←clas]
  exact even_row rem (at_fermat ha ord up du)

theorem pair_or_empty {C : ℕ} {S : Finset ℕ} (small : (repeated S).card≤2)
    (ev : Even (hits S C).card) : hits S C=∅ ∨ hits S C=repeated S := by
  by_cases e : hits S C=∅
  · exact Or.inl e
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e)
  have sub : hits S C⊆repeated S := Finset.filter_subset _ _
  obtain ⟨k,hk⟩ := ev
  exact Or.inr (Finset.eq_of_subset_of_card_le sub (by omega))

end FermatInternalParity

/- In every admissible branch the non-Fermat component paying odd total
valuation is based at a prime congruent to seven modulo twelve. This uses
the two possible ordinary suppliers of five, 19 and 79. -/
namespace FermatCollectiveShape
open Finset FermatOddSources FermatCollective

private theorem shape {u e : ℕ} (ou : Odd u) (four : 4∣1+u^e) :
    u%4=3 ∧ Odd e := by
  have uodd := Nat.odd_iff.mp ou
  have rem : u%4=3 := by
    by_contra no
    have m : u≡1 [MOD 4] := by change u%4=1%4; omega
    have p := m.pow e
    simp only [one_pow] at p
    change u^e%4=1%4 at p
    omega
  refine ⟨rem,?_⟩
  apply Nat.not_even_iff_odd.mp
  rintro ⟨k,hk⟩
  have sq : u^2≡1 [MOD 4] := by change u^2%4=1%4; rw [Nat.pow_mod,rem]
  have ps := sq.pow k
  rw [one_pow,←pow_mul] at ps
  have eq : e=2*k := by omega
  rw [←eq] at ps
  change u^e%4=1%4 at ps
  omega


private theorem no_eighty {t : ℕ} (tp : t.Prime) (t2 : t≠2) (t5 : t≠5) : ¬t∣80 := by
  intro d
  have e : t∣2^4*5 := d
  rcases tp.dvd_mul.mp e with e|e
  · exact t2 ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp (tp.dvd_of_dvd_pow e))
  · exact t5 ((Nat.prime_dvd_prime_iff_eq tp (by decide : Nat.Prime 5)).mp e)

theorem payer {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (high : 1024≤padicValNat 2 n) (four : 4∣padicValNat 2 n)
    (pure : ordCompl[2] (padicValNat 2 n)=1)
    (five : 5∈n.primeFactors) (simple : n.factorization 5=1) (three : n.factorization 3=1)
    (exclusive : ∀r∈n.primeFactors,3∣shift n r → r=5)
    (choices : ∃w∈n.primeFactors.erase 2,n.factorization w=1 ∧ (w=19 ∨ w=79)) :
    ∃u∈n.primeFactors.erase 2,u%12=7 ∧ Odd (n.factorization u) ∧ Even ((shift n u).factorization 2) ∧
      ¬u∣2^padicValNat 2 n+1 ∧ Odd (mass (recipients n) (shift n u)) ∧
      ∃t∈recipients n,Odd ((shift n u).factorization t) := by
  obtain ⟨w,mw,ew,small⟩ := choices
  have dw : 5∣w+1 := by rcases small with h|h <;> rw [h] <;> decide
  have low : w < 47637 := by omega
  have wr : w%3=1 := by omega
  obtain ⟨u,mu,notF,om,t,mt,ot⟩ := FermatAllDonors.outside hn high four pure five simple exclusive
    ⟨w,mw,ew,dw,low,wr⟩
  obtain ⟨t5,mt2⟩ := mem_erase.mp mt
  obtain ⟨t2,mt3⟩ := mem_erase.mp mt2
  obtain ⟨tm,tr⟩ := mem_filter.mp mt3
  have tp := Nat.prime_of_mem_primeFactors tm
  have not80 := no_eighty tp t2 t5
  have large : 6 < t := by have := tp.two_le; omega
  have um := mem_of_mem_erase mu
  have up := Nat.prime_of_mem_primeFactors um
  let C := shift n u
  have C0 : C≠0 := by dsimp [C,shift]; positivity
  have dt : t∣C := Nat.dvd_of_factorization_pos ot.pos.ne'
  have not5 : ¬5∣C := by
    intro d
    have eq := (FermatFiveTerminal.identify hn simple mu d mw ew dw low).1
    have c : C=w+1 := by change 1+u^n.factorization u=w+1; rw [eq,ew,pow_one,add_comm]
    rw [c] at dt
    have d80 : w+1∣80 := by rcases small with h|h <;> rw [h] <;> decide
    exact not80 (dt.trans d80)
  have u5 : u≠5 := by
    rintro rfl
    have c : C=6 := by change 1+5^n.factorization 5=6; rw [simple,pow_one]
    have := Nat.le_of_dvd (by decide : 0 < 6) (c ▸ dt : t∣6)
    omega
  have u3 : u≠3 := by
    rintro rfl
    have c : C=4 := by change 1+3^n.factorization 3=4; rw [three,pow_one]
    exact not80 ((c ▸ dt : t∣4).trans (by decide))
  have np : ¬3∣u := fun d=>u3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three up).mp d).symm
  have npow : ¬3∣u^n.factorization u := fun d=>np (Nat.prime_three.dvd_of_dvd_pow d)
  have no3 : ¬3∣C := fun d=>u5 (exclusive u um d)
  have rem : C%3=2 := by change ¬3∣1+u^n.factorization u at no3; dsimp [C,shift]; omega
  have v := Nat.factorization_def n Nat.prime_two
  have d2 := Nat.dvd_of_factorization_pos (show n.factorization 2≠0 by omega)
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d2,hn.2.ne'⟩
  have cover : C.primeFactors⊆n.primeFactors := by
    intro r mr
    by_cases r2 : r=2
    · exact r2 ▸ two
    exact mem_of_mem_erase (member hn um (Nat.prime_of_mem_primeFactors mr) r2 (Nat.dvd_of_mem_primeFactors mr))
  have sign := odd_of_two (FermatCollective.sign C0 no3 cover) rem
  rw [decompose two five,Nat.factorization_eq_zero_of_not_dvd not5,add_zero] at sign
  have eo : Even (C.factorization 2) := by
    apply Nat.even_iff.mpr
    have os := Nat.odd_iff.mp sign
    have om' : mass (recipients n) C%2=1 := Nat.odd_iff.mp om
    omega
  have ou := up.odd_of_ne_two (ne_of_mem_erase mu)
  have de : 2∣C := by
    change 2∣1+u^n.factorization u
    rw [add_comm]
    exact (show Odd (u^n.factorization u) from ou.pow).add_one.two_dvd
  have pos := Nat.prime_two.factorization_pos_of_dvd C0 de
  have fourC : 4∣C := (Nat.prime_two.pow_dvd_iff_le_factorization C0).mpr
    (show 2≤C.factorization 2 by obtain ⟨k,hk⟩ := eo; omega)
  obtain ⟨u4,exp⟩ := shape ou fourC
  have u1 : u%3=1 := by
    by_contra no
    have r : u≡2 [MOD 3] := by change u%3=2%3; omega
    obtain ⟨k,hk⟩ := exp
    have sq : u^2≡1 [MOD 3] := (r.pow 2).trans (by decide : (2:ℕ)^2≡1 [MOD 3])
    have p : u^n.factorization u≡2 [MOD 3] := by
      rw [hk,pow_succ,pow_mul]
      simpa using (sq.pow k).mul r
    change u^n.factorization u%3=2%3 at p
    change ¬3∣1+u^n.factorization u at no3
    omega
  exact ⟨u,mu,by omega,exp,eo,notF,om,t,mt,ot⟩

end FermatCollectiveShape

/- A prime seven modulo twelve cannot be supplied by an even power.
When an ordinary Fermat divisor supplies it directly, the ratio of its
shift to the recipient is fourteen modulo twenty-four. -/

namespace FermatSevenUpstream
open Finset FermatOddSources

theorem exponent_odd {u v e : ℕ} (up : u.Prime) (ur : u%12=7)
    (dv : u∣1+v^e) : Odd e := by
  let : Fact u.Prime := ⟨up⟩
  apply Nat.not_even_iff_odd.mp
  rintro ⟨k,hk⟩
  have zero := (ZMod.natCast_eq_zero_iff (1+v^e) u).mpr dv
  push_cast at zero
  apply (ZMod.mod_four_ne_three_of_sq_eq_neg_one (p:=u) (y:=(v:ZMod u)^k) ?_) (by omega)
  rw [pow_two,←pow_add,←hk]
  linear_combination zero

theorem upstream {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (d2 : 2∣n)
    (mu : u∈n.primeFactors.erase 2) (ur : u%12=7) (outside : ¬u∣2^padicValNat 2 n+1)
    (five : n.factorization 5=1) (three : n.factorization 3=1)
    (exclusive : ∀r∈n.primeFactors,3∣shift n r → r=5) :
    ∃v∈n.primeFactors.erase 2,u∣shift n v ∧ Odd (n.factorization v) ∧
      v%3=1 ∧ v≠u := by
  have m := mem_of_mem_erase mu
  have up := Nat.prime_of_mem_primeFactors m
  have eu := up.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors m)
  have b := LTS1052S4E.source_budget hn d2 up (ne_of_mem_erase mu)
  rw [Nat.factorization_eq_zero_of_not_dvd outside,zero_add] at b
  have src : ∃v∈n.primeFactors.erase 2,u∣shift n v := by
    by_contra! no
    have z : ∀v∈n.primeFactors.erase 2,(1+v^n.factorization v).factorization u=0 :=
      fun v mv => Nat.factorization_eq_zero_of_not_dvd (no v mv)
    rw [Finset.sum_eq_zero z] at b
    omega
  obtain ⟨v,mv,dv⟩ := src
  have vm := mem_of_mem_erase mv
  have vp := Nat.prime_of_mem_primeFactors vm
  have odd := exponent_odd up ur dv
  have hi : 6 < u := by omega
  have v5 : v≠5 := by
    rintro rfl
    have ss : shift n 5=6 := by rw [shift,five,pow_one]
    have := Nat.le_of_dvd (by decide : 0 < 6) (ss ▸ dv : u∣6)
    omega
  have v3 : v≠3 := by
    rintro rfl
    have ss : shift n 3=4 := by rw [shift,three,pow_one]
    have := Nat.le_of_dvd (by decide : 0 < 4) (ss ▸ dv : u∣4)
    omega
  have v1 : v%3=1 := by
    have np : ¬3∣v := fun d=>v3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three vp).mp d).symm
    by_contra no
    have r : v≡2 [MOD 3] := by change v%3=2%3; omega
    obtain ⟨k,hk⟩ := odd
    have sq := (r.pow 2).trans (by decide : (2:ℕ)^2≡1 [MOD 3])
    have p : v^n.factorization v≡2 [MOD 3] := by
      rw [hk,pow_succ,pow_mul]
      simpa using (sq.pow k).mul r
    change v^n.factorization v%3=2%3 at p
    exact v5 (exclusive v vm (by dsimp [shift]; omega))
  have ne : v≠u := by
    rintro rfl
    have self := dvd_pow_self v eu.ne'
    exact vp.not_dvd_one ((Nat.dvd_add_left self).mp dv)
  exact ⟨v,mv,dv,odd,v1,ne⟩

theorem fermat_ratio {u v a : ℕ} (ur : u%12=7) (vp : v.Prime) (v1 : v%3=1)
    (high : 1024≤a) (pure : ordCompl[2] a=1) (fv : v∣2^a+1) (dv : u∣v+1) :
    ∃k,v+1=u*k ∧ k%24=14 ∧ 14*u≤v+1 ∧ (¬7∣v+1 → 38*u≤v+1) := by
  let j := a.factorization 2
  have eq : a=2^j := LTS1052S4E.power_two_exponent pure
  have j2 : 1 < j := by
    by_contra! low
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) low
    rw [←eq] at le
    omega
  have four := FermatFiveTerminal.fermat_divisor eq j2 vp fv
  have da : 2∣a := by have := dvd_pow_self 2 (show j≠0 by omega); rwa [←eq] at this
  have d8 : 8∣v-1 := (Nat.mul_dvd_mul_left 4 da).trans four
  have vpos := vp.two_le
  obtain ⟨k,e⟩ := dv
  have h : (v+1)%24=(u*k)%24 := congrArg (fun s:ℕ=>s%24) e
  rw [Nat.mul_mod] at h
  have ulo : u%24=7 ∨ u%24=19 := by omega
  have lo : (v+1)%24=2 := by omega
  rw [lo] at h
  have cert : ∀j:Fin 24,(7*j.val)%24=2 ∨ (19*j.val)%24=2 → j.val=14 := by decide +kernel
  have kr : k%24=14 := cert ⟨_,Nat.mod_lt k (by decide)⟩ (by
    rcases ulo with hh|hh
    · exact Or.inl (hh ▸ h.symm)
    · exact Or.inr (hh ▸ h.symm))
  refine ⟨k,e,kr,?_,?_⟩
  · rw [e,mul_comm u]
    exact Nat.mul_le_mul_right u (by omega)
  · intro no
    have ne : k≠14 := by
      rintro rfl
      rw [e] at no
      exact no ((by decide : 7∣14).mul_left u)
    rw [e,mul_comm u]
    exact Nat.mul_le_mul_right u (by omega)

end FermatSevenUpstream
