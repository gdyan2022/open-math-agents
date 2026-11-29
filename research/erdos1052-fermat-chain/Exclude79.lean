import OMAReductions.ResFermatUpstream79

/-! The completed upstream 79 family implies a binary exponent at most nine
for the sparse Fermat-chain branch. This is an application of the proof by
@adammcarter, not a new elimination of the 79 family.

To reproduce the import in the standard reduction playground, copy the
unmodified proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H2.R1.H2.lean
from commit 04e1a59b4017ce64833bc727c2ff9305c940d399 to
OMAReductions/ResFermatUpstream79.lean in that playground. Build that module
before this file. The last theorem supplies the enlarged-support residue
condition used by the older 19 reductions. -/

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

/- Apply @adammcarter's completed 79 case to the Fermat-to-Fermat chain.
The sibling proof is replayed unchanged from 04e1a59b40. Its two shrink
theorems and its joint zero theorem need a single residue witness in S.
The conclusion here is the explicit bound nine before imposing the
large binary exponent of the current problem. -/

namespace FermatExclude79
open Finset FermatOddSources

theorem bound {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (sizes : ∀p∈S,128≤p ∧ S.card+3≤p)
    (prod : (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))))≤2101/2097)
    (four : 4∣padicValNat 2 n) (three : n.factorization 3=1)
    (five : n.factorization 5=1) (m79 : 79∈n.primeFactors)
    (seed : ∃z∈S,z∣2^padicValNat 2 n+1 ∧ z%3=2) : padicValNat 2 n≤9 := by
  by_contra! high
  have hN : ∀z∈S,z.Prime ∧ 128≤z ∧ S.card+3≤z := fun z mz =>
    ⟨((hS z).mp mz).1,sizes z mz⟩
  have hs : ∀r∈n.primeFactors,r≠2 → r∉S → n.factorization r=1 := by
    intro r mr r2 outside
    have rp := Nat.prime_of_mem_primeFactors mr
    have pos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mr)
    by_contra! ne
    have sq := (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2≤n.factorization r by omega)
    exact outside ((hS r).mpr ⟨rp,r2,sq⟩)
  have tiny {r : ℕ} (rlo : r < 128) : r∉S := fun m=>by have := (sizes r m).1; omega
  have d3 : 3∣n := Nat.dvd_of_factorization_pos (show n.factorization 3≠0 by omega)
  have d5 : 5∣n := Nat.dvd_of_factorization_pos (show n.factorization 5≠0 by omega)
  have d79 := Nat.dvd_of_mem_primeFactors m79
  have e79 := hs 79 m79 (by decide) (tiny (by decide))
  have d7 : 7∣n := by
    by_contra non
    have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1.two_adic_le_nine_of_no_five_chain
      hn hN prod hs (fun _ d _ _ _ _ _ => non d)
    omega
  have no19 : ¬19∣n := by
    intro dv
    have m19 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),dv,hn.2.ne'⟩
    have e19 := hs 19 m19 (by decide) (tiny (by decide))
    have d19' : 5∣shift n 19 := by rw [shift,e19,pow_one]; decide
    have d79' : 5∣shift n 79 := by rw [shift,e79,pow_one]; decide
    have := unique hn (by decide : Nat.Prime 5) (by decide) five m19 m79 d19' d79'
    omega
  have sixteen := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R1.two_adic_core
    hn hS sizes prod d5 four).1
  rcases OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H2_R1.core_without_19
    hn hS sizes prod four d5 d7 no19 ⟨79,by decide,d79,tiny (by decide),by decide⟩
    with small | ⟨_,d13,profile,cases⟩
  · omega
  have zero : padicValNat 2 n=0 := by
    by_contra nz
    have left : 631∣n := cases.elim id (fun d1663=>
      (Erdos1052C7b.shrink1663 hn hS sizes prod d5 sixteen d79 d13 profile d1663).resolve_left nz)
    have right := (Erdos1052C9.shrink631 hn hS sizes prod d3 d5 d7 sixteen d79 d13 profile left).resolve_left nz
    exact nz (Erdos1052C11.joint_zero hn hS sizes prod seed d3 d5 d7 sixteen d79 d13 profile left right)
  omega

end FermatExclude79

/- A residue witness in the exact repeated support gives the universal
residue clause used in the earlier nineteen reductions. Small ordinary
suppliers of five also remain outside every admissible enlarged support. -/

namespace FermatResidueLift
open Finset FermatOddSources

theorem all_supersets {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (seed : ∃z∈S,z∣2^padicValNat 2 n+1 ∧ z%3=2)
    (exclusive : ∀r∈n.primeFactors,3∣shift n r → r=5) :
    ∀N : Finset ℕ,S⊆N → (∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      (∃z∈N,z∣2^padicValNat 2 n+1 ∧ z%3=2) ∧
      ∀z∈N,z%3=2 → Even (n.factorization z) := by
  obtain ⟨s,ms,ds,sr⟩ := seed
  intro N sub adm
  refine ⟨⟨s,sub ms,ds,sr⟩,?_⟩
  intro z mz rem
  obtain ⟨zp,lo,_⟩ := adm z mz
  by_contra bad
  have oz := Nat.not_even_iff_odd.mp bad
  have zm := Nat.mem_primeFactors.mpr ⟨zp,Nat.dvd_of_factorization_pos oz.pos.ne',hn.2.ne'⟩
  obtain ⟨k,hk⟩ := oz
  have sq : z^2≡1 [MOD 3] := by change z^2%3=1%3; rw [Nat.pow_mod,rem]
  have oddpow : z^n.factorization z≡2 [MOD 3] := by
    rw [hk,pow_succ,pow_mul]
    simpa using (sq.pow k).mul (show z≡2 [MOD 3] from rem)
  change z^n.factorization z%3=2%3 at oddpow
  have eq := exclusive z zm (by dsimp [shift]; omega)
  omega

end FermatResidueLift
