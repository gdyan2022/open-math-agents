import FourteenthOrdinaryBounds
import OrdinaryValuationRemainder

/-! The four smallest exterior primes together cannot supply the binary
valuation. An even exterior count then leaves at least two more primes. -/
namespace FermatSixteenOrdinary
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatFourteenthActual

def loss (z : ℕ) := if z=65537 then 364 else 607

private theorem val_le {p k : ℕ} (h : p+1<2^(k+1)) : (p+1).factorization 2 ≤ k := by
  by_contra! ge
  have dv := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr
    (show k+1 ≤ (p+1).factorization 2 by omega)
  exact (not_le_of_gt h) (Nat.le_of_dvd (Nat.succ_pos p) dv)

theorem remaining {n y z q r t s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne : y≠z)
    (large : ∀p∈({y,z}:Finset ℕ),223 ≤ p) (ey : Even (n.factorization y)) (ez : Even (n.factorization z))
    (known : core⊆ordinary n {y,z}) (qm : q∈ordinary n {y,z}\core)
    (rm : r∈ordinary n {y,z}\insert q core) (tm : t∈ordinary n {y,z}\insert r (insert q core))
    (sm : s∈ordinary n {y,z}\C q r t) (qr : q<r) (rt : r<t) (ts : t<s)
    (qb : q<177482) (rb : r ≤ 40000000) (tb : t ≤ 26100000000) (sb : s ≤ FermatFourteenthNumbers.cap z) :
    n.factorization 2-loss z ≤ ∑p∈ordinary n {y,z}\insert s (C q r t),(p+1).factorization 2 := by
  let P := ordinary n {y,z}
  let X := P\core
  let T := X\{q,r}
  have ro : r∈X := mem_sdiff.mpr ⟨(mem_sdiff.mp rm).1,fun h=>(mem_sdiff.mp rm).2 (mem_insert_of_mem h)⟩
  have w := (FermatFourOutsideSharp.remaining hn two spec ne large ey ez known qm ro qr.ne qb rb).2
  change n.factorization 2-73 ≤ ∑p∈T,(p+1).factorization 2 at w
  have firstTwo : T=P\insert r (insert q core) := by
    ext p
    simp only [T,X,mem_sdiff,mem_insert,mem_singleton]
    tauto
  have sm' : s∈P\insert r (insert q core) := mem_sdiff.mpr
    ⟨(mem_sdiff.mp sm).1,fun h=>(mem_sdiff.mp sm).2 (mem_insert_of_mem h)⟩
  have sub : ({t,s}:Finset ℕ)⊆T := by
    rw [firstTwo]
    intro u mu
    simp only [mem_insert,mem_singleton] at mu
    rcases mu with h|h
    · exact h ▸ tm
    · exact h ▸ sm'
  have splitSum := sum_sdiff sub (f:=fun p:ℕ=>(p+1).factorization 2)
  have rest : T\{t,s}=P\insert s (C q r t) := by
    ext p
    simp only [T,X,C,mem_sdiff,mem_insert,mem_singleton]
    tauto
  rw [rest,sum_pair ts.ne] at splitSum
  have tv : (t+1).factorization 2 ≤ 34 := val_le (by norm_num; omega)
  change n.factorization 2-loss z ≤ ∑p∈P\insert s (C q r t),(p+1).factorization 2
  by_cases low : z=65537
  · simp only [FermatFourteenthNumbers.cap,low,if_true] at sb
    have sv : (s+1).factorization 2 ≤ 257 := val_le (by norm_num at sb ⊢; omega)
    simp only [loss,low,if_true]
    omega
  · simp only [FermatFourteenthNumbers.cap,low,if_false] at sb
    have sv : (s+1).factorization 2 ≤ 500 := val_le (by norm_num at sb ⊢; omega)
    simp only [loss,low,if_false]
    omega

theorem sixteen {n y z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne : y≠z) (yl : 25000 ≤ y) (yh : y ≤ FermatBaseInterval.maximumY)
    (branch : (z=65537 ∧ 40423 ≤ y ∧ 16 ≤ n.factorization z) ∨ (167772161 ≤ z ∧ z%3=2))
    (ey : Even (n.factorization y)) (ez : Even (n.factorization z))
    (ab : 1616 ≤ n.factorization 2) (known : core⊆ordinary n {y,z}) :
    6 ≤ (ordinary n {y,z}\core).card ∧ 16 ≤ (ordinary n {y,z}).card ∧
      ∃q∈ordinary n {y,z}\core,∃r∈ordinary n {y,z}\insert q core,
      ∃t∈ordinary n {y,z}\insert r (insert q core),∃s∈ordinary n {y,z}\C q r t,
        (∀v∈ordinary n {y,z}\core,q ≤ v) ∧
        (∀v∈ordinary n {y,z}\insert q core,r ≤ v) ∧
        (∀v∈ordinary n {y,z}\insert r (insert q core),t ≤ v) ∧
        (∀v∈ordinary n {y,z}\C q r t,s ≤ v) ∧
        n.factorization 2-loss z ≤ ∑p∈ordinary n {y,z}\insert s (C q r t),(p+1).factorization 2 := by
  obtain ⟨q,qm,r,rm,t,tm,s,sm,qr,rt,ts,qc,rc,tc,sc,mq,mr,mt,ms⟩ :=
    FermatFourteenthWindow.first_four hn two spec ne yl yh branch ab known
  have zl : 223 ≤ z := by rcases branch with h|h <;> omega
  have large (p : ℕ) (mp : p∈({y,z}:Finset ℕ)) : 223 ≤ p := by
    simp only [mem_insert,mem_singleton] at mp
    rcases mp with h|h <;> omega
  have qb : q<177482 := by unfold FermatEleventhActual.cutoff at qc; split at qc <;> omega
  have rb : r ≤ 40000000 := by unfold FermatTwelfthActual.limit at rc; split at rc <;> omega
  have tail := remaining hn two spec ne large ey ez known qm rm tm sm qr rt ts qb rb tc sc
  let P := ordinary n {y,z}
  let K := insert s (C q r t)
  have positive : 0<n.factorization 2-loss z := by unfold loss; split <;> omega
  have existsMore : (P\K).Nonempty := by
    by_contra empty
    have eq := not_nonempty_iff_eq_empty.mp empty
    change n.factorization 2-loss z ≤ ∑p∈P\K,(p+1).factorization 2 at tail
    rw [eq,sum_empty] at tail
    omega
  have subsetK : K⊆P := insert_subset (mem_sdiff.mp sm).1 (insert_subset (mem_sdiff.mp tm).1
    (insert_subset (mem_sdiff.mp rm).1 (insert_subset (mem_sdiff.mp qm).1 known)))
  have orderedCard : K.card=14 := by
    change (insert s (C q r t)).card=14
    rw [card_insert_of_notMem (mem_sdiff.mp sm).2,C,card_insert_of_notMem (mem_sdiff.mp tm).2,
      card_insert_of_notMem (mem_sdiff.mp rm).2,card_insert_of_notMem (mem_sdiff.mp qm).2]
    decide +kernel
  have more := card_pos.mpr existsMore
  have size := card_sdiff_add_card_eq_card subsetK
  have cardCore : core.card=10 := by decide +kernel
  have central := card_sdiff_add_card_eq_card known
  obtain ⟨k,even⟩ := FermatOutsideParity.even_card hn two spec ne (by omega) (by omega) known
  change (P\core).card+core.card=P.card at central
  change (P\core).card=k+k at even
  change 6 ≤ (P\core).card ∧ 16 ≤ P.card ∧ _
  exact ⟨by omega,by omega,q,qm,r,rm,t,tm,s,sm,mq,mr,mt,ms,tail⟩

end FermatSixteenOrdinary
