import FourteenOrdinaryPrimes

/-! An ordinary shift of size at most forty million outside the ten-prime
core cannot consume twenty powers of two. This improves the exponent
threshold forcing fourteen ordinary primes from 80 to 74. -/
namespace FermatFourOutsideSharp
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior

private def small : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,47}
private theorem cert : ∀k:Fin 39,0<k.val → ∃p∈small,p∣k.val ∨ p∣2^20*k.val-1 := by decide +kernel
private theorem specs : ∀p∈small,p.Prime ∧ p≠2 ∧ p<223 := by decide +kernel

theorem val_nineteen {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (large : ∀p∈S,223 ≤ p)
    (base : core⊆ordinary n S) (rm : r∈ordinary n S) (out : r∉core) (cap : r ≤ 40000000) :
    (r+1).factorization 2 ≤ 19 := by
  by_contra! ge
  have dv := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr
    (show 20 ≤ (r+1).factorization 2 by omega)
  obtain ⟨k,eq⟩ := dv
  change r+1=2^20*k at eq
  have value : 2^20=1048576 := by decide
  have line : r+1=1048576*k := by simpa only [value] using eq
  have index : k<39 := by omega
  obtain ⟨p,mp,dv|dv⟩ := cert ⟨k,index⟩ (by change 0<k; omega)
  · have kp : k∣r+1 := by rw [eq]; exact dvd_mul_left k (2^20)
    obtain ⟨pr,p2,low⟩ := specs p mp
    have bound := FermatEleventhParent.no_small hn two spec large base
      (fun u mu h=>FermatCoreGap.gap hn spec base u mu (by omega)) rm out pr p2 (dv.trans kp)
    omega
  · change p∣2^20*k-1 at dv
    rw [←eq,Nat.add_sub_cancel] at dv
    obtain ⟨pr,_,pl⟩ := specs p mp
    have different := (Nat.prime_dvd_prime_iff_eq pr (prime rm).1).mp dv
    omega

private theorem small_weight {q : ℕ} (qb : q < 177482) : (q+1).factorization 2 ≤ 17 := by
  by_contra! ge
  have div := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr
    (show 18 ≤ (q+1).factorization 2 by omega)
  have h := Nat.le_of_dvd (Nat.succ_pos q) div
  norm_num at h
  omega

/-- All remaining ordinary primes outside the core carry at least a-73
powers of two in their shifts. The two given primes need only have the
stated bounds, and need not be the first two. -/
theorem remaining {n y z q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne : y≠z) (large : ∀p∈({y,z}:Finset ℕ),223 ≤ p)
    (ey : Even (n.factorization y)) (ez : Even (n.factorization z)) (known : core⊆ordinary n {y,z})
    (qm : q∈ordinary n {y,z}\core) (rm : r∈ordinary n {y,z}\core) (qr : q≠r)
    (qb : q<177482) (rb : r ≤ 40000000) :
    let tail := (ordinary n {y,z}\core)\{q,r}
    n.factorization 2 = 37 + (q+1).factorization 2 + (r+1).factorization 2 +
      ∑p∈tail,(p+1).factorization 2 ∧
    n.factorization 2 - 73 ≤ ∑p∈tail,(p+1).factorization 2 := by
  let X := ordinary n {y,z}\core
  have sub : ({q,r}:Finset ℕ) ⊆ X := by
    intro u mu
    simp only [mem_insert,mem_singleton] at mu
    rcases mu with h|h
    · exact h ▸ qm
    · exact h ▸ rm
  have pieces := sum_sdiff sub (f:=fun u:ℕ=>(u+1).factorization 2)
  rw [sum_pair qr] at pieces
  have w := FermatFourOutside.mass hn two ne spec ey ez known
  change n.factorization 2=37+∑p∈X,(p+1).factorization 2 at w
  have qv := small_weight qb
  have rv := val_nineteen hn two spec large known (mem_sdiff.mp rm).1 (mem_sdiff.mp rm).2 rb
  dsimp only
  change n.factorization 2 = 37 + (q+1).factorization 2 + (r+1).factorization 2 +
    (∑p∈X\{q,r},(p+1).factorization 2) ∧ n.factorization 2-73 ≤ ∑p∈X\{q,r},(p+1).factorization 2
  omega

theorem actual_tail {n y z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne : y≠z) (yl : 25000 ≤ y)
    (branch : (z=65537 ∧ 40423 ≤ y) ∨ (167772161 ≤ z ∧ z%3=2))
    (ey : Even (n.factorization y)) (ez : Even (n.factorization z))
    (a48 : 48 ≤ n.factorization 2) (known : core⊆ordinary n {y,z}) :
    ∃q∈ordinary n {y,z}\core,∃r∈ordinary n {y,z}\insert q core,
      q<r ∧ (∀s∈ordinary n {y,z}\core,q ≤ s) ∧ (∀s∈ordinary n {y,z}\insert q core,r ≤ s) ∧
      n.factorization 2-73 ≤ ∑p∈(ordinary n {y,z}\core)\{q,r},(p+1).factorization 2 := by
  obtain ⟨q,qm,r,rm,qr,cq,cr,mq,mr,_⟩ := FermatTwelfthActual.least_two hn two spec ne yl
    branch a48 known (FermatCoreGap.gap hn spec known)
  have zl : 223 ≤ z := by rcases branch with h|h <;> omega
  have large (u : ℕ) (mu : u∈({y,z}:Finset ℕ)) : 223 ≤ u := by
    simp only [mem_insert,mem_singleton] at mu
    rcases mu with h|h <;> omega
  have out : r∈ordinary n {y,z}\core := mem_sdiff.mpr
    ⟨(mem_sdiff.mp rm).1,fun h=>(mem_sdiff.mp rm).2 (mem_insert_of_mem h)⟩
  have qb : q < 177482 := by unfold FermatEleventhActual.cutoff at cq; split at cq <;> omega
  have rb : r ≤ 40000000 := by unfold FermatTwelfthActual.limit at cr; split at cr <;> omega
  exact ⟨q,qm,r,rm,qr,mq,mr,(remaining hn two spec ne large ey ez known qm out qr.ne qb rb).2⟩

theorem four {n y z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne : y≠z) (yl : 25000 ≤ y)
    (branch : (z=65537 ∧ 40423 ≤ y) ∨ (167772161 ≤ z ∧ z%3=2))
    (ey : Even (n.factorization y)) (ez : Even (n.factorization z))
    (a74 : 74 ≤ n.factorization 2) (known : core⊆ordinary n {y,z}) :
    4 ≤ (ordinary n {y,z}\core).card ∧ 14 ≤ (ordinary n {y,z}).card := by
  let X := ordinary n {y,z}\core
  have zl : 223 ≤ z := by rcases branch with h|h <;> omega
  have large (u : ℕ) (mu : u∈({y,z}:Finset ℕ)) : 223 ≤ u := by
    simp only [mem_insert,mem_singleton] at mu
    rcases mu with h|h <;> omega
  obtain ⟨q,qm,r,rm,qr,capq,capr,_,_,_⟩ := FermatTwelfthActual.least_two hn two spec ne yl
    branch (by omega) known (FermatCoreGap.gap hn spec known)
  have mx : r∈X := mem_sdiff.mpr
    ⟨(mem_sdiff.mp rm).1,fun h=>(mem_sdiff.mp rm).2 (mem_insert_of_mem h)⟩
  have sub : ({q,r}:Finset ℕ) ⊆ X := by
    intro u mu
    simp only [mem_insert,mem_singleton] at mu
    rcases mu with h|h
    · exact h ▸ qm
    · exact h ▸ mx
  have three : 3 ≤ X.card := by
    by_contra! smallCard
    have size : ({q,r}:Finset ℕ).card=2 := card_pair qr.ne
    have short : X={q,r} := (eq_of_subset_of_card_le sub (by omega)).symm
    have weight := FermatFourOutside.mass hn two ne spec ey ez known
    change n.factorization 2=37+∑p∈X,(p+1).factorization 2 at weight
    rw [short,sum_pair qr.ne] at weight
    have qb : q < 177482 := by unfold FermatEleventhActual.cutoff at capq; split at capq <;> omega
    have rb : r ≤ 40000000 := by unfold FermatTwelfthActual.limit at capr; split at capr <;> omega
    have qv := small_weight qb
    have rv := val_nineteen hn two spec large known (mem_sdiff.mp mx).1 (mem_sdiff.mp mx).2 rb
    omega
  obtain ⟨k,ev⟩ := FermatOutsideParity.even_card hn two spec ne (by omega) (by omega) known
  change X.card=k+k at ev
  have total := card_sdiff_add_card_eq_card known
  have ck : core.card=10 := by decide +kernel
  change X.card+core.card=(ordinary n {y,z}).card at total
  change 4 ≤ X.card ∧ _
  omega

end FermatFourOutsideSharp
