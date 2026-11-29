import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

namespace FermatOddSources
open Finset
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

namespace FermatActualExterior
open Finset
def ordinary (n : ℕ) (S : Finset ℕ) := (n.primeFactors.erase 2).filter (fun p=>p∉S)
theorem prime {n : ℕ} {S : Finset ℕ} {p : ℕ} (mem : p∈ordinary n S) : p.Prime ∧ p≠2 :=
  ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp mem).1),ne_of_mem_erase (mem_filter.mp mem).1⟩

end FermatActualExterior

namespace FermatBand7933
def core : Finset ℕ := {3,5,7,19,31,223,607,3967,7933,19423}
def blocked : Finset ℕ := {3,5,7,19,31,607,3967}
end FermatBand7933

/-! A common ordinary supplier of 7933 and 19423 in the sparse
7933--19423 branch. Both targets occur once. Seven other core primes
already have their unique suppliers in the ten-prime core. For a supplier
below 7704132949999 only 223 can remain in the odd cofactor. A proper
factor certificate then leaves just two possible values. -/
namespace FermatCommon7933
open Finset FermatBand7933 FermatActualExterior

def Alternatives (p : ℕ) : Prop :=
  p=4930645087 ∨ p=1099533854623 ∨ 7704132949999≤p

private theorem cofactor {v : ℕ} (pos : 0<v) (small : v<25000)
    (factors : ∀r:ℕ,r.Prime → r∣v → r=223) : v=1 ∨ v=223 := by
  by_cases one : v=1
  · exact Or.inl one
  have eq := factors v.minFac (Nat.minFac_prime one) (Nat.minFac_dvd v)
  have dvd : 223∣v := eq ▸ Nat.minFac_dvd v
  obtain ⟨w,hw⟩ := dvd
  by_cases wh : w=1
  · exact Or.inr (by omega)
  have pr := Nat.minFac_prime wh
  have dw := Nat.minFac_dvd w
  have wv : w∣v := hw ▸ dvd_mul_left w 223
  have rr := factors w.minFac pr (dw.trans wv)
  rw [rr] at dw
  have wpos : 0<w := by omega
  have := Nat.le_of_dvd wpos dw
  omega

private theorem table : ∀k:Fin 15,∀v∈({1,223}:Finset ℕ),
    let p := 308165318*(2^k.val*v)-1
    p<7704132949999 → p=4930645087 ∨ p=1099533854623 ∨
    ∃r∈({3,5,7,19,23,47,103,131,90841,96589}:Finset ℕ),1<r ∧ r<p ∧ r∣p := by decide +kernel

private theorem core_facts {r : ℕ} (mr : r∈core) : r.Prime ∧ r≠2 ∧ r≤19423 := by
  simp only [core,mem_insert,mem_singleton] at mr
  rcases mr with h|h|h|h|h|h|h|h|h|h <;> subst r <;> norm_num

set_option maxHeartbeats 800000 in
theorem classify {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀r:ℕ,r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (large : ∀r∈S,25000≤r)
    (known : ∀r∈core,r∣n)
    (gap : ∀r:ℕ,r.Prime → r≠2 → r∣n → ¬r^2∣n → r<49468 → r∈core)
    (pm : p∈ordinary n S) (d1 : 7933∣p+1) (d2 : 19423∣p+1) : Alternatives p := by
  by_cases high : 7704132949999≤p
  · exact Or.inr (Or.inr high)
  obtain ⟨pp,p2⟩ := prime pm
  have both := (show Nat.Coprime 7933 19423 by decide).mul_dvd_of_dvd_of_dvd d1 d2
  have be := (show Nat.Coprime 2 (7933*19423) by decide).mul_dvd_of_dvd_of_dvd
    ((pp.odd_of_ne_two p2).add_one.two_dvd) both
  change 308165318∣p+1 at be
  obtain ⟨u,hu⟩ := be
  have up : 0<u := by omega
  have us : u<25000 := by omega
  have pf : p∈n.primeFactors := mem_of_mem_erase (mem_filter.mp pm).1
  have one (r : ℕ) (m : r∈ordinary n S) : n.factorization r=1 := by
    obtain ⟨rp,r2⟩ := prime m
    have dv := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp m).1)
    have pos := rp.factorization_pos_of_dvd hn.2.ne' dv
    by_contra! ne
    exact (mem_filter.mp m).2 ((spec r).mpr ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have shift (r : ℕ) (m : r∈ordinary n S) : FermatOddSources.shift n r=r+1 := by
    simp only [FermatOddSources.shift,one r m,pow_one,add_comm]
  have base : core⊆ordinary n S := by
    intro r mr
    have facts := core_facts mr
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨facts.2.1,Nat.mem_primeFactors.mpr ⟨facts.1,known r mr,hn.2.ne'⟩⟩,
      fun h=>by have := large r h; omega⟩
  have oddfactor (r : ℕ) (rp : r.Prime) (r2 : r≠2) (rd : r∣u) : r=223 := by
    have rs := (Nat.le_of_dvd up rd).trans_lt us
    have dr : r∣p+1 := hu ▸ rd.mul_left 308165318
    have rr := FermatOddSources.member hn pf rp r2 (by simpa only [shift p pm] using dr)
    have dn := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase rr)
    have no : r∉S := fun mr=>(not_lt_of_ge (large r mr)) rs
    have nonsq : ¬r^2∣n := fun sq=>no ((spec r).mpr ⟨rp,r2,sq⟩)
    have mc := gap r rp r2 dn nonsq (by omega)
    have free : r∉blocked := by
      intro used
      have occupied : ∀s∈blocked,∃v∈core,s∣v+1 := by decide +kernel
      obtain ⟨v,mv,dv⟩ := occupied r used
      have vm := base mv
      have same := FermatOddSources.unique hn rp r2 (one r (base mc)) pf
        (mem_of_mem_erase (mem_filter.mp vm).1) (by simpa only [shift p pm] using dr)
        (by simpa only [shift v vm] using dv)
      have low := (by decide : ∀s∈core,s≤19423) v mv
      omega
    have away : ¬r∣308165318 := by
      intro rb
      have sq : r^2∣p+1 := by rw [hu,pow_two]; exact mul_dvd_mul rb rd
      have tot := (show r^2∣FermatOddSources.shift n p by simpa only [shift p pm] using sq).trans
        (dvd_prod_of_mem (FermatOddSources.shift n) pf)
      rw [FermatOddSources.total hn] at tot
      exact nonsq (((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2 |>.dvd_of_dvd_mul_left tot)
    exact (by decide : ∀s∈core,s∉blocked → ¬s∣308165318 → s=223) r mc free away
  let k := u.factorization 2
  let v := u/2^k
  have id : 2^k*v=u := Nat.ordProj_mul_ordCompl_eq_self u 2
  have vp : 0<v := Nat.ordCompl_pos 2 up.ne'
  have vu : v∣u := Nat.ordCompl_dvd u 2
  have no2 : ¬2∣v := Nat.not_dvd_ordCompl Nat.prime_two up.ne'
  have two := cofactor vp ((Nat.le_of_dvd up vu).trans_lt us)
    (fun r pr dv=>oddfactor r pr (by rintro rfl; exact no2 dv) (dv.trans vu))
  have kl : k<15 := by
    by_contra! bad
    have t := (Nat.pow_le_pow_right (by decide : 0<2) bad).trans (Nat.le_mul_of_pos_right (2^k) vp)
    rw [id] at t
    norm_num at t
    omega
  have mv : v∈({1,223}:Finset ℕ) := by simpa only [mem_insert,mem_singleton] using two
  have h := table ⟨k,kl⟩ v mv
  change 308165318*(2^k*v)-1<7704132949999 → 308165318*(2^k*v)-1=4930645087 ∨
    308165318*(2^k*v)-1=1099533854623 ∨ ∃r∈({3,5,7,19,23,47,103,131,90841,96589}:Finset ℕ),
    1<r ∧ r<308165318*(2^k*v)-1 ∧ r∣308165318*(2^k*v)-1 at h
  rw [id,←hu,Nat.add_sub_cancel] at h
  rcases h (by omega) with yes|yes|⟨r,_,_,_,dv⟩
  · exact Or.inl yes
  · exact Or.inr (Or.inl yes)
  · rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega

theorem bounds {p : ℕ} (h : Alternatives p) :
    4930645087≤p ∧ (p%4=1 → 7704132949999≤p) ∧ ((p+1).factorization 2≠5 → 7704132949999≤p) := by
  rcases h with eq|eq|hi
  · subst p
    exact ⟨by decide,by decide,by decide +kernel⟩
  · subst p
    exact ⟨by decide,by decide,by decide +kernel⟩
  · exact ⟨by omega,fun _=>hi,fun _=>hi⟩

/-- This even-exponent criterion includes the high-order Fermat roots.
Squareness of -1 suffices independently of the value of the order. -/
theorem even_power {p b a : ℕ} (h : Alternatives p) (pp : p.Prime) (even : Even a) (root : p∣b^a+1) :
    7704132949999≤p := by
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨j,hj⟩ := even
  have zero := (ZMod.natCast_eq_zero_iff (b^a+1) p).mpr root
  push_cast at zero
  have mod := ZMod.mod_four_ne_three_of_sq_eq_neg_one (p:=p) (y:=(b:ZMod p)^j) (by
    rw [pow_two,←pow_add,←hj]
    linear_combination zero)
  rcases h with eq|eq|hi <;> omega

end FermatCommon7933

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro n hn S spec large
  dsimp only
  intro known gap p pm away d1 d2
  have ordinary : p∈FermatActualExterior.ordinary n S := Finset.mem_filter.mpr ⟨pm,away⟩
  have result := FermatCommon7933.classify hn spec large known gap ordinary d1 d2
  exact ⟨result,fun b e ev dv=>FermatCommon7933.even_power result (FermatActualExterior.prime ordinary).1 ev dv⟩
