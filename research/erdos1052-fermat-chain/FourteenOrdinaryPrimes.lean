import TwelfthOrdinaryBounds

/-! The number of ordinary primes outside the ten-prime core is even in
the two-repeat branch. Cancel the single common factor of three in the
core products, then reduce the ordinary-component balance modulo three. -/
namespace FermatOutsideParity
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior

theorem even_card {n y z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ, p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne:y≠z) (yl:3<y) (zl:3<z) (known:core⊆ordinary n {y,z}) :
    Even (ordinary n {y,z} \ core).card := by
  let X:=ordinary n {y,z} \ core
  have modQ (p:ℕ) (hp:p∈X) : p ≡ 1 [MOD 3] := FermatEleventhBoundary.residue hn two spec known p hp
  have top : (∏p∈X,(p+1)) ≡ 2^X.card [MOD 3] := by
    simpa using (Nat.ModEq.prod (s:=X) (g:=fun _=>2) (fun p hp=>(modQ p hp).add_right 1))
  have bot : (∏p∈X,p) ≡ 1 [MOD 3] := Nat.ModEq.prod_one modQ
  have num : (∏p∈core,(p+1))=3*3411254130881236828160 := by decide +kernel
  have den : (∏p∈core,p)=3*1705661545033712774795 := by decide +kernel
  have b:=balance hn two spec
  rw [←prod_sdiff known (f:=fun p=>p+1),←prod_sdiff known (f:=fun p=>p),num,den,pow_succ,
      shifted,powers,prod_insert (show y∉{z} by simpa using ne),prod_singleton,
      prod_insert (show y∉{z} by simpa using ne),prod_singleton] at b
  let a:=2^n.factorization 2
  let u:=y^n.factorization y
  let v:=z^n.factorization z
  let L:=∏p∈X,(p+1)
  let R:=∏p∈X,p
  change (a+1)*((1+u)*(1+v))*(L*(3*3411254130881236828160))=
    a*2*(u*v)*(R*(3*1705661545033712774795)) at b
  have red : ((a+1)*((1+u)*(1+v))*L)*3411254130881236828160 =
      (a*2*(u*v)*R)*1705661545033712774795 := by
    linarith only [b]
  have nz (p k:ℕ) (pr:p.Prime) (big:3<p) : ¬3∣p^k := by
    intro h
    have d:3∣p:=Nat.prime_three.dvd_of_dvd_pow h
    rcases (Nat.dvd_prime pr).mp d with h|h <;> omega
  have ua : u%3≠0:=fun h=>nz y _ ((spec y).mp (by simp)).1 yl (Nat.dvd_of_mod_eq_zero h)
  have va : v%3≠0:=fun h=>nz z _ ((spec z).mp (by simp)).1 zl (Nat.dvd_of_mod_eq_zero h)
  have aa : a%3≠0:=fun h=>(by
    have d:3∣2:=Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    omega)
  by_contra nod
  obtain ⟨k,co⟩:=Nat.not_even_iff_odd.mp nod
  have power : 2^X.card ≡ 2 [MOD 3] := by
    change X.card=2*k+1 at co
    rw [co,pow_succ,pow_mul]
    simpa using (((by decide : (2:ℕ)^2 ≡ 1 [MOD 3]).pow k).mul_right 2)
  have la : L ≡ 2 [MOD 3] := top.trans power
  have ha : a ≡ a%3 [MOD 3] := by exact (Nat.mod_modEq a 3).symm
  have hu : u ≡ u%3 [MOD 3] := by exact (Nat.mod_modEq u 3).symm
  have hv : v ≡ v%3 [MOD 3] := by exact (Nat.mod_modEq v 3).symm
  have lhs:=((((ha.add_right 1).mul ((hu.add_left 1).mul (hv.add_left 1))).mul la).mul
    (by decide : 3411254130881236828160 ≡ 2 [MOD 3]))
  have rhs:=((((ha.mul_right 2).mul (hu.mul hv)).mul bot).mul
    (by decide : 1705661545033712774795 ≡ 2 [MOD 3]))
  rw [red] at lhs
  have E:=lhs.symm.trans rhs
  have ac : a%3=1 ∨ a%3=2 := by omega
  have uc : u%3=1 ∨ u%3=2 := by omega
  have vc : v%3=1 ∨ v%3=2 := by omega
  rcases ac with ac|ac <;> rcases uc with uc|uc <;> rcases vc with vc|vc <;>
    rw [ac,uc,vc] at E <;> norm_num [Nat.ModEq] at E

end FermatOutsideParity

/-! The two-adic balance forces at least four ordinary primes outside the
ten-prime core. The valuation identity is the unpartitioned calculation of
FermatOutsideWeight.balance, applied before separating binary roots. -/
namespace FermatFourOutside
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatOddSources

private theorem val_one {x:ℕ} (r:x%4=2) : x.factorization 2=1 := by
  have nz : x≠0 := by omega
  have pos := Nat.prime_two.factorization_pos_of_dvd nz (by omega : 2∣x)
  have no : ¬(2:ℕ)^2∣x := by change ¬4∣x; omega
  have lim : ¬2 ≤ x.factorization 2 := fun hi=>no ((Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr hi)
  omega

private theorem repeat_one {p e:ℕ} (odd:Odd p) (ev:Even e) : (1+p^e).factorization 2=1 := by
  have par := Nat.odd_iff.mp odd
  have two : p%4=1 ∨ p%4=3 := by omega
  have square : p^2 ≡ 1 [MOD 4] := by
    change p^2%4=1
    rw [Nat.pow_mod]
    rcases two with eq|eq <;> rw [eq] <;> decide
  obtain ⟨k,exp⟩ := ev.two_dvd
  have powered := square.pow k
  rw [one_pow,←pow_mul,←exp] at powered
  change p^e%4=1 at powered
  apply val_one
  omega

theorem mass {n y z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (oddTwo : 2∣n) (ne : y≠z)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ey : Even (n.factorization y)) (ez : Even (n.factorization z)) (known : core⊆ordinary n {y,z}) :
    n.factorization 2 = 37 + ∑p∈ordinary n {y,z}\core,(p+1).factorization 2 := by
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,oddTwo,hn.2.ne'⟩
  let S:Finset ℕ:={y,z}
  let P:=ordinary n S
  let F (u:ℕ):=(shift n u).factorization 2
  have present (u:ℕ) (h:u∈S) : u∈n.primeFactors.erase 2 := by
    obtain ⟨pr,nt,d⟩ := (spec u).mp h
    exact mem_erase.mpr ⟨nt,Nat.mem_primeFactors.mpr
      ⟨pr,(dvd_pow_self u (by decide : 2≠0)).trans d,hn.2.ne'⟩⟩
  have full : ∑u∈n.primeFactors,F u = 1+n.factorization 2 := by
    have val:=congrArg (fun t:ℕ=>t.factorization 2) (total hn)
    change (∏u∈n.primeFactors,shift n u).factorization 2=(2*n).factorization 2 at val
    rw [Nat.factorization_prod_apply (fun u _=>by unfold shift; omega),
        Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization_self] at val
    exact val
  have a0 : n.factorization 2≠0 := (Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors two)).ne'
  have b0 : F 2=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dv
    exact (by decide : ¬(2:ℕ)∣1) ((Nat.dvd_add_left (dvd_pow_self 2 a0)).mp dv)
  have union := sum_erase_add n.primeFactors F two
  rw [b0,add_zero] at union
  have filterEq : (n.primeFactors.erase 2).filter (fun p=>p∈S)=S := by
    ext p
    exact ⟨fun m=>(mem_filter.mp m).2,fun m=>mem_filter.mpr ⟨present p m,m⟩⟩
  have parts := sum_filter_add_sum_filter_not (n.primeFactors.erase 2) (fun p=>p∈S) F
  rw [filterEq] at parts
  change (∑p∈S,F p)+(∑p∈P,F p)=_ at parts
  have base (u:ℕ) (mu:u∈S) (e:Even (n.factorization u)) : F u=1 := by
    obtain ⟨up,un,_⟩:=(spec u).mp mu
    exact repeat_one (up.odd_of_ne_two un) e
  have sy := base y (by simp [S]) ey
  have sz := base z (by simp [S]) ez
  have ssum : ∑p∈S,F p=2 := by
    simp [S,ne,sy,sz]
  have ordinary_one {p:ℕ} (mem:p∈P) : n.factorization p=1 := by
    obtain ⟨pr,nt⟩ := prime mem
    have pos := pr.factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp mem).1))
    by_contra! bad
    exact (mem_filter.mp mem).2 ((spec p).mpr ⟨pr,nt,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have row {p:ℕ} (mem:p∈P) : F p=(p+1).factorization 2 := by
    simp only [F,shift,ordinary_one mem,pow_one,add_comm (1:ℕ)]
  have rows : (∑p∈P,F p)=∑p∈P,(p+1).factorization 2 := sum_congr rfl (fun _ mp=>row mp)
  have divide := sum_sdiff known (f:=fun p:ℕ=>(p+1).factorization 2)
  have fixed : (∑p∈core,(p+1).factorization 2)=36 := by decide +kernel
  change (∑p∈P\core,(p+1).factorization 2)+(∑p∈core,(p+1).factorization 2)=
    ∑p∈P,(p+1).factorization 2 at divide
  change n.factorization 2=37+∑p∈P\core,(p+1).factorization 2
  rw [fixed] at divide
  omega

private theorem val_cap {p k : ℕ} (small : p+1 < 2^(k+1)) : (p+1).factorization 2 ≤ k := by
  by_contra! ge
  have div := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr
    (show k+1 ≤ (p+1).factorization 2 by omega)
  exact (not_le_of_gt small) (Nat.le_of_dvd (Nat.succ_pos p) div)

theorem three {n y z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne : y≠z) (yl : 25000 ≤ y)
    (branch : (z=65537 ∧ 40423 ≤ y) ∨ (167772161 ≤ z ∧ z%3=2))
    (ey : Even (n.factorization y)) (ez : Even (n.factorization z))
    (a80 : 80 ≤ n.factorization 2) (known : core⊆ordinary n {y,z}) :
    3 ≤ (ordinary n {y,z}\core).card := by
  let X := ordinary n {y,z}\core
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
  by_contra! small
  have size : ({q,r}:Finset ℕ).card=2 := card_pair qr.ne
  have short : X={q,r} := (eq_of_subset_of_card_le sub (by change X.card<3 at small; omega)).symm
  have weight := mass hn two ne spec ey ez known
  change n.factorization 2=37+∑p∈X,(p+1).factorization 2 at weight
  rw [short,sum_pair qr.ne] at weight
  have qb : q < 177482 := by unfold FermatEleventhActual.cutoff at capq; split at capq <;> omega
  have rb : r ≤ 40000000 := by unfold FermatTwelfthActual.limit at capr; split at capr <;> omega
  have qv := val_cap (p:=q) (k:=17) (by norm_num; omega)
  have rv := val_cap (p:=r) (k:=25) (by norm_num; omega)
  omega

theorem four {n y z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne : y≠z) (yl : 25000 ≤ y)
    (branch : (z=65537 ∧ 40423 ≤ y) ∨ (167772161 ≤ z ∧ z%3=2))
    (ey : Even (n.factorization y)) (ez : Even (n.factorization z))
    (a80 : 80 ≤ n.factorization 2) (known : core⊆ordinary n {y,z}) :
    4 ≤ (ordinary n {y,z}\core).card ∧ 14 ≤ (ordinary n {y,z}).card := by
  have lower := three hn two spec ne yl branch ey ez a80 known
  have zl : 3<z := by rcases branch with h|h <;> omega
  obtain ⟨k,even⟩ := FermatOutsideParity.even_card hn two spec ne (by omega) zl known
  have size := card_sdiff_add_card_eq_card known
  have coreSize : core.card=10 := by decide +kernel
  omega

end FermatFourOutside
