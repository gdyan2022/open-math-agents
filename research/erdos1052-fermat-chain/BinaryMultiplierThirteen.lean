import CommonSupplierRows

/-! A pair of coprime residue-two divisors of a single binary component must
use the same repeated prime when both are coprime to 5 and 65537. -/
namespace FermatK4BinaryMultiplier
open Finset FermatBand7933 FermatActualExterior FermatOddSources
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

theorem forced {n y b:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (spec:∀p:ℕ,p∈({65537,y}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (yl:25000≤y) (known:∀p∈core,p∣n)
    (gap:∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core)
    (two:2∈n.primeFactors) (div:b∣shift n 2) (res:b%3=2) (cop:b.Coprime (2*5*65537)) :
    y∣b := by
  obtain ⟨q,qp,qb,qr⟩ := exists_prime_mod3 b res
  have avoid (d:ℕ) (dd:d∣2*5*65537) : q≠d := by
    rintro rfl
    exact qp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd qb dd)
  have q2 := avoid 2 (by decide)
  have q5 := avoid 5 (by decide)
  have qz := avoid 65537 (by decide)
  by_contra no
  have qy : q≠y := by rintro rfl; exact no qb
  have qm : q∈ordinary n {65537,y} := mem_filter.mpr
    ⟨member hn two qp q2 (qb.trans div),by simp [qz,qy]⟩
  have large (p:ℕ) (hp:p∈({65537,y}:Finset ℕ)) : 25000≤p := by
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with h|h <;> omega
  obtain ⟨_,small,big⟩ := FermatTwoEven7933.ordinary_data hn spec large known gap
  by_cases less : q<49468
  · have coreq := small q qm less
    have unique : ∀r∈core,r%3=2 → r=5 := by decide
    exact q5 (unique q coreq qr)
  · have := big q qm (by omega)
    omega

theorem exclude_thirteen {n y m:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (spec:∀p:ℕ,p∈({65537,y}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (yl:25000≤y) (known:∀p∈core,p∣n)
    (gap:∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core)
    (om:Odd m) (eq:n.factorization 2=16*m) : ¬13∣m := by
  rintro ⟨t,et⟩
  have ot : Odd t := by apply Nat.odd_iff.mpr; have := Nat.odd_iff.mp om; omega
  have nonzero : n.factorization 2≠0 := by have := Nat.odd_iff.mp om; omega
  have two : 2∈n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    exact ⟨Nat.prime_two,Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne' |>.mpr (by omega),hn.2.ne'⟩
  have fd : 2^208+1∣shift n 2 := by
    have layer := ot.nat_add_dvd_pow_add_pow ((2:ℕ)^208) 1
    simpa only [shift,eq,et,one_pow,←pow_mul,show 16*(13*t)=208*t by ring,add_comm (1:ℕ)] using layer
  have left := forced hn spec yl known gap two
    ((by decide : 23877647873∣2^208+1).trans fd) (by decide) (by decide)
  have right := forced hn spec yl known gap two
    ((by decide : 715668470267111297∣2^208+1).trans fd) (by decide) (by decide)
  have both := Nat.dvd_gcd left right
  rw [show Nat.gcd 23877647873 715668470267111297=1 by decide] at both
  exact ((spec y).mp (by simp)).1.not_dvd_one both

end FermatK4BinaryMultiplier

