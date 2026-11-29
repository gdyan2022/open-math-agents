import TwelfthOrdinaryBounds

/-! Factorizations of the shift of the twelfth ordinary prime in the ten-prime
core of @jaredsaintaubin. We apply the ordinary-prime closure, uniqueness and
square exclusion of Adam Carter, and the explicit two-prime bounds. -/
namespace FermatTwelfthCandidates
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatEleventhFront
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts two_mul_le)

def oddFactors (r : ℕ) : Finset ℕ := (r+1).primeFactors.erase 2

/-- Ordinary endpoints used by q are unavailable to r. Every odd prime in this
shift occurs exactly once, also when that prime is repeated in n. -/
theorem decomposition {n y z q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (yl : 25000 ≤ y) (zl : 25000 ≤ z) (base : core ⊆ ordinary n {y,z})
    (qm : q ∈ ordinary n {y,z}) (rm : r ∈ ordinary n {y,z} \ insert q core)
    (least : ∀s ∈ ordinary n {y,z} \ insert q core, r ≤ s) (cap : r ≤ 40000000) :
    0 < (r+1).factorization 2 ∧
    r+1 = 2^(r+1).factorization 2 * ∏u∈oddFactors r,u ∧
    ∀u∈oddFactors r,(r+1).factorization u=1 ∧
      (u=y ∨ u=z ∨ (u∈insert q front ∧ ¬u∣q+1)) := by
  let P := ordinary n {y,z}
  obtain ⟨pm,out⟩ := mem_sdiff.mp rm
  obtain ⟨rp,r2⟩ := prime pm
  have even := (rp.odd_of_ne_two r2).add_one.two_dvd
  have twoMem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,Nat.succ_ne_zero r⟩
  have twoPos := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero r) even
  obtain ⟨cl,_,unique,_,_,square,_,_⟩ := facts
    (fun u (mu : u∈P) => prime mu)
    (fun _ pr dv => kernel (fun u mu => ((spec u).mp mu).1) pr dv) (balance hn two spec)
  have control (u : ℕ) (mu : u∈oddFactors r) : (r+1).factorization u=1 ∧
      (u=y ∨ u=z ∨ (u∈insert q front ∧ ¬u∣q+1)) := by
    have rf := mem_of_mem_erase mu
    have up := Nat.prime_of_mem_primeFactors rf
    have u2 := ne_of_mem_erase mu
    have ud := Nat.dvd_of_mem_primeFactors rf
    have pos : 0 < (r+1).factorization u :=
      up.factorization_pos_of_dvd (Nat.succ_ne_zero r) ud
    by_cases exc : u∈({y,z}:Finset ℕ)
    · simp only [mem_insert,mem_singleton] at exc
      have lower : 25000 ≤ u := by rcases exc with h|h <;> omega
      have upper : (r+1).factorization u < 2 := by
        by_contra! ge
        have dv := (up.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr ge
        have lim := (Nat.pow_le_pow_left lower 2).trans (Nat.le_of_dvd (Nat.succ_pos r) dv)
        norm_num at lim
        omega
      exact ⟨by omega,exc.imp_right Or.inl⟩
    · have ordinaryU := cl u up u2 exc r pm ud
      have prior : u∈insert q core := by
        by_contra away
        have bound := two_mul_le up u2 rp r2 ud
        have := least u (mem_sdiff.mpr ⟨ordinaryU,away⟩)
        have := up.two_le
        omega
      have single : (r+1).factorization u < 2 := by
        by_contra! ge
        have dv := (up.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr ge
        exact square u up u2 exc r pm (by simpa [pow_two] using dv)
      have fresh : ¬u∣q+1 := by
        intro dv
        have eq := unique u up u2 exc r pm q qm ud dv
        exact out (eq ▸ mem_insert_self q core)
      have allowed : u∈insert q front := by
        rcases mem_insert.mp prior with eq|cm
        · exact mem_insert.mpr (Or.inl eq)
        · have exposed : u∈EarlierPairArithmetic.FermatExterior.frontier core := by
            refine mem_filter.mpr ⟨cm,?_⟩
            intro v mv dv
            have eq := unique u up u2 exc r pm v (base mv) ud dv
            exact out (mem_insert_of_mem (eq.symm ▸ mv))
          exact mem_insert_of_mem (core_paths.2 ▸ exposed)
      exact ⟨by omega,Or.inr (Or.inr ⟨allowed,fresh⟩)⟩
  refine ⟨twoPos,?_,control⟩
  calc r+1 = ∏u∈(r+1).primeFactors,u^(r+1).factorization u :=
         Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero r)
       _ = 2^(r+1).factorization 2 * ∏u∈oddFactors r,u^(r+1).factorization u :=
         (mul_prod_erase _ (fun u=>u^(r+1).factorization u) twoMem).symm
       _ = _ := by
         congr 1
         exact prod_congr rfl (fun u mu => by rw [(control u mu).1,pow_one])

def lowOdds (q y z : ℕ) : Finset ℕ := {1,223,7933,19423,q,y,z}
def highOdds (q y : ℕ) : Finset ℕ :=
  {1,223,7933,19423,q,y,223*7933,223*19423,223*q,223*y}

private theorem limited {D : Finset ℕ}
    (floor : ∀u∈D,u≠223 → 7933 ≤ u) (bound : (∏u∈D,u) ≤ 20000000) :
    (∏u∈D,u)=1 ∨ (∏u∈D,u)=223 ∨
      ∃t∈D,t≠223 ∧ ((∏u∈D,u)=t ∨ (∏u∈D,u)=223*t) := by
  have positive (u : ℕ) (mu : u∈D) : 1 ≤ u := by
    by_cases eq : u=223
    · omega
    · have := floor u mu eq
      omega
  let E := D.erase 223
  by_cases non : E.Nonempty
  · obtain ⟨t,mt⟩ := non
    have td := mem_of_mem_erase mt
    have nt := ne_of_mem_erase mt
    have only : E={t} := by
      ext v
      constructor
      · intro mv
        apply mem_singleton.mpr
        by_contra diff
        have vd := mem_of_mem_erase mv
        have nv := ne_of_mem_erase mv
        have sub : ({v,t}:Finset ℕ)⊆D := by
          intro x mx
          simp only [mem_insert,mem_singleton] at mx
          rcases mx with rfl|rfl <;> assumption
        have le := prod_le_prod_of_subset_of_one_le (f:=fun j:ℕ=>j) sub
          (fun j _ => Nat.zero_le _) (fun j mj _ => positive j mj)
        rw [prod_pair diff] at le
        have lim := (Nat.mul_le_mul (floor v vd nv) (floor t td nt)).trans (le.trans bound)
        norm_num at lim
      · intro h
        exact (mem_singleton.mp h) ▸ mt
    right; right
    refine ⟨t,td,nt,?_⟩
    by_cases c : 223∈D
    · right
      have erase := mul_prod_erase D (fun u:ℕ=>u) c
      change 223 * (∏u∈E,u) = ∏u∈D,u at erase
      simpa only [only,prod_singleton] using erase.symm
    · left
      have eq : D=E := (erase_eq_of_notMem c).symm
      rw [eq,only,prod_singleton]
  · have empty : E=∅ := not_nonempty_iff_eq_empty.mp non
    by_cases c : 223∈D
    · right; left
      have erase := mul_prod_erase D (fun u:ℕ=>u) c
      change 223 * (∏u∈E,u) = ∏u∈D,u at erase
      simpa only [empty,prod_empty,mul_one] using erase.symm
    · left
      have eq : D=E := (erase_eq_of_notMem c).symm
      rw [eq,empty,prod_empty]

/-- The actual dyadic exponent is positive. The odd multiplier is one of seven
forms in the small branch and one of ten forms in the large branch. -/
theorem candidates {n y z q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (yl : 25000 ≤ y) (branch : z=65537 ∨ 167772161 ≤ z) (base : core ⊆ ordinary n {y,z})
    (qm : q ∈ ordinary n {y,z}) (qlo : 7933 ≤ q) (rm : r ∈ ordinary n {y,z} \ insert q core)
    (least : ∀s ∈ ordinary n {y,z} \ insert q core, r ≤ s) (cap : r ≤ FermatTwelfthActual.limit z) :
    let d := ∏u∈oddFactors r,u
    0 < (r+1).factorization 2 ∧ r+1=2^(r+1).factorization 2*d ∧
      d∈(if z=65537 then lowOdds q y z else highOdds q y) ∧
      ∀u∈oddFactors r,(r+1).factorization u=1 ∧
        (u=y ∨ u=z ∨ (u∈insert q front ∧ ¬u∣q+1)) := by
  have maxr : r ≤ 40000000 := by
    unfold FermatTwelfthActual.limit at cap
    split at cap <;> omega
  have zl : 25000 ≤ z := by rcases branch with h|h <;> omega
  obtain ⟨kp,fac,control⟩ := decomposition hn two spec yl zl base qm rm least maxr
  let D := oddFactors r
  let d := ∏u∈D,u
  change 0 < (r+1).factorization 2 ∧ r+1=2^(r+1).factorization 2*d ∧
    d∈(if z=65537 then lowOdds q y z else highOdds q y) ∧ _ 
  have powlo := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ (r+1).factorization 2 by omega)
  have twice : 2*d ≤ r+1 := by
    exact (Nat.mul_le_mul_right d (by simpa only [pow_one] using powlo)).trans fac.ge
  have casesOf (u : ℕ) (mu : u∈D) :
      u=y ∨ u=z ∨ u=q ∨ u=223 ∨ u=7933 ∨ u=19423 := by
    simpa only [front,mem_insert,mem_singleton] using (control u mu).2.imp_right
      (fun h => h.imp_right And.left)
  have floor (u : ℕ) (mu : u∈D) (ne : u≠223) : 7933 ≤ u := by
    rcases casesOf u mu with h|h|h|h|h|h <;> omega
  have forms := limited (D:=D) floor (show d ≤ 20000000 by omega)
  refine ⟨kp,fac,?_,control⟩
  by_cases low : z=65537
  · rw [if_pos low]
    have maxLow : r ≤ 2500000 := by simpa [FermatTwelfthActual.limit,low] using cap
    rcases forms with h|h|⟨t,mt,ne,h|h⟩ <;> change d=_ at h
    · simp [h,lowOdds]
    · simp [h,lowOdds]
    · rcases casesOf t mt with e|e|e|e|e|e <;> simp [h,e,lowOdds]
    · have := floor t mt ne
      omega
  · rw [if_neg low]
    have big : 167772161 ≤ z := branch.resolve_left low
    have casesHigh (t : ℕ) (mt : t∈D) : t=y ∨ t=q ∨ t=7933 ∨ t=19423 ∨ t=223 := by
      have dv := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase mt)
      have le := Nat.le_of_dvd (Nat.succ_pos r) dv
      rcases casesOf t mt with h|h|h|h|h|h <;> omega
    rcases forms with h|h|⟨t,mt,ne,h|h⟩ <;> change d=_ at h
    · simp [h,highOdds]
    · simp [h,highOdds]
    · rcases casesHigh t mt with e|e|e|e|e <;> simp [h,e,highOdds]
    · rcases casesHigh t mt with e|e|e|e|e
      all_goals first | exact (ne e).elim | simp [h,e,highOdds]

end FermatTwelfthCandidates

/-! Simultaneous descriptions of the first two ordinary primes above the
ten-prime core. The second shift has a squarefree odd part. -/
namespace FermatTwelfthCandidatePair
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatTwelfthCandidates

theorem pair {n y z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne : y≠z) (yl : 25000 ≤ y)
    (branch : (z=65537 ∧ 40423 ≤ y) ∨ (167772161 ≤ z ∧ z%3=2))
    (a48 : 48 ≤ n.factorization 2) (known : core ⊆ ordinary n {y,z})
    (small : ∀p∈ordinary n {y,z},p<49468 → p∈core) :
    ∃q∈ordinary n {y,z}\core,∃r∈ordinary n {y,z}\insert q core,
      q<r ∧ q<FermatEleventhActual.cutoff z ∧ r ≤ FermatTwelfthActual.limit z ∧
      (∀s∈ordinary n {y,z}\core,q ≤ s) ∧
      (∀s∈ordinary n {y,z}\insert q core,r ≤ s) ∧
      (q=63463 ∨ q=131071 ∨ q=155383 ∨ q=2*y-1 ∨ q=4*y-1) ∧
      (∃i:ℕ,0 < i ∧ ∃d∈(if z=65537 then lowOdds q y z else highOdds q y),r+1=2^i*d) ∧
      ∀u∈oddFactors r,(r+1).factorization u=1 ∧
        (u=y ∨ u=z ∨ (u∈insert q front ∧ ¬u∣q+1)) := by
  obtain ⟨q,qm,r,rm,qr,qcap,rcap,qmin,rmin,row⟩ :=
    FermatTwelfthActual.least_two hn two spec ne yl branch a48 known small
  have qlo : 7933 ≤ q := by
    by_contra! h
    exact (mem_sdiff.mp qm).2 (small q (mem_sdiff.mp qm).1 (by omega))
  obtain ⟨ip,eq,allowed,control⟩ := candidates hn two spec yl (branch.imp And.left And.left)
    known (mem_sdiff.mp qm).1 qlo rm rmin rcap
  exact ⟨q,qm,r,rm,qr,qcap,rcap,qmin,rmin,row,⟨_,ip,_,allowed,eq⟩,control⟩

end FermatTwelfthCandidatePair

/-! Exact prime rows for the constant odd multipliers in the twelfth ordinary
prime shift. This also tests the three constant possibilities for the eleventh
prime, both alone and in product with 223. Each excluded row supplies a
proper divisor; no primality oracle is used. -/
namespace FermatTwelfthFixedRows
open Finset FermatTwelfthCandidates

def lowMultipliers : Finset ℕ := {1,223,7933,19423,65537,63463,131071,155383}
def highMultipliers : Finset ℕ :=
  {1,223,7933,19423,223*7933,223*19423,63463,131071,155383,223*63463,223*131071,223*155383}
def lowRows : Finset (ℕ×ℕ) :=
  {(1,131071),(1,524287),(7933,1015423),(19423,155383),(65537,262147)}
def highRows : Finset (ℕ×ℕ) :=
  {(1,131071),(1,524287),(7933,63463),(7933,1015423),(19423,155383),
   (223*19423,8662657),(131071,4194271)}
private def witnesses : Finset ℕ := {5,7,11,13,17,19,31,47,71,89,97,991,2693}

private def Covers (lo hi : ℕ) (ds : Finset ℕ) (rows : Finset (ℕ×ℕ)) : Prop :=
  ∀d∈ds,∀i:Fin 26,let r := 2^i.val*d-1
    0 < i.val → lo ≤ r → r ≤ hi → r%3=1 →
      (d,r)∈rows ∨ ∃f∈witnesses,1<f ∧ f<r ∧ f∣r

private instance (lo hi : ℕ) (ds : Finset ℕ) (rows : Finset (ℕ×ℕ)) :
    Decidable (Covers lo hi ds rows) := by unfold Covers; infer_instance

set_option maxRecDepth 6000 in
private theorem lowCheck : Covers 63464 2500000 lowMultipliers lowRows := by decide +kernel
set_option maxRecDepth 6000 in
private theorem highCheck : Covers 50222 40000000 highMultipliers highRows := by decide +kernel

private theorem read_rows {lo hi d i r : ℕ} {ds : Finset ℕ} {rows : Finset (ℕ×ℕ)}
    (check : Covers lo hi ds rows) (pr : r.Prime) (dm : d∈ds) (ip : 0 < i)
    (eq : r+1=2^i*d) (rl : lo ≤ r) (rh : r ≤ hi) (maxh : hi ≤ 40000000)
    (res : r%3=1) : (d,r)∈rows := by
  have dp : 0 < d := by by_contra! h; simp [show d=0 by omega] at eq
  have ie : i < 26 := by
    by_contra! ge
    have pow := Nat.pow_le_pow_right (by decide : 0<2) ge
    have le := pow.trans (Nat.le_mul_of_pos_right (2^i) dp)
    rw [←eq] at le
    norm_num at le
    omega
  have rr : 2^i*d-1=r := by omega
  have row := check d dm ⟨i,ie⟩
  change 0 < i → lo ≤ 2^i*d-1 → 2^i*d-1 ≤ hi → (2^i*d-1)%3=1 →
    (d,2^i*d-1)∈rows ∨ ∃f∈witnesses,1<f ∧ f<2^i*d-1 ∧ f∣2^i*d-1 at row
  rw [rr] at row
  rcases row ip rl rh res with yes|⟨f,_,one,lt,dv⟩
  · exact yes
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega

theorem low {d i r : ℕ} (pr : r.Prime) (dm : d∈lowMultipliers) (ip : 0 < i)
    (eq : r+1=2^i*d) (rl : 63464 ≤ r) (rh : r ≤ 2500000) (res : r%3=1) : (d,r)∈lowRows :=
  read_rows lowCheck pr dm ip eq rl rh (by decide) res

theorem high {d i r : ℕ} (pr : r.Prime) (dm : d∈highMultipliers) (ip : 0 < i)
    (eq : r+1=2^i*d) (rl : 50222 ≤ r) (rh : r ≤ 40000000) (res : r%3=1) : (d,r)∈highRows :=
  read_rows highCheck pr dm ip eq rl rh le_rfl res

end FermatTwelfthFixedRows

/-! Eliminate the eleventh prime as an independent parameter in the twelfth
prime candidate list, using the finite proper-divisor certificates. -/
namespace FermatTwelfthOneParameter
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatTwelfthCandidates FermatTwelfthFixedRows

def lowVariable (y : ℕ) : Finset ℕ := {y,2*y-1,4*y-1}
def highVariable (y : ℕ) : Finset ℕ := {y,2*y-1,4*y-1,223*y,223*(2*y-1)}

theorem low_list {r q y i d : ℕ} (pr : r.Prime) (res : r%3=1)
    (yl : 40423 ≤ y) (ql : 63463 ≤ q) (qr : q<r) (rh : r ≤ 2500000)
    (row : q=63463 ∨ q=131071 ∨ q=155383 ∨ q=2*y-1 ∨ q=4*y-1)
    (ip : 0 < i) (dm : d∈lowOdds q y 65537) (eq : r+1=2^i*d) :
    (d,r)∈lowRows ∨ (d∈lowVariable y ∧ i ≤ 5) := by
  by_cases fixed : d∈lowMultipliers
  · exact Or.inl (low pr fixed ip eq (by omega) rh res)
  right
  have variableMem : d∈lowVariable y := by
    simp only [lowOdds,mem_insert,mem_singleton] at dm
    rcases dm with h|h|h|h|h|h|h
    all_goals try (solve | exfalso; apply fixed; simp [h,lowMultipliers])
    all_goals try (solve | simp [h,lowVariable])
    rcases row with u|u|u|u|u
    all_goals try (solve | exfalso; apply fixed; simp [h,u,lowMultipliers])
    all_goals simp [h,u,lowVariable]
  refine ⟨variableMem,?_⟩
  have floor : 40423 ≤ d := by
    simp only [lowVariable,mem_insert,mem_singleton] at variableMem
    rcases variableMem with e|e|e <;> omega
  by_contra! ge
  have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (show 6 ≤ i by omega)) floor
  rw [←eq] at h
  norm_num at h
  omega

theorem high_list {r q y i d : ℕ} (pr : r.Prime) (res : r%3=1)
    (yl : 25000 ≤ y) (ql : 50221 ≤ q) (qr : q<r) (rh : r ≤ 40000000)
    (row : q=63463 ∨ q=131071 ∨ q=155383 ∨ q=2*y-1 ∨ q=4*y-1)
    (ip : 0 < i) (dm : d∈highOdds q y) (eq : r+1=2^i*d) :
    (d,r)∈highRows ∨ (d∈highVariable y ∧ i ≤ 10) := by
  by_cases fixed : d∈highMultipliers
  · exact Or.inl (high pr fixed ip eq (by omega) rh res)
  right
  have twoPow : 2 ≤ 2^i := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ i by omega)
  have twice := (Nat.mul_le_mul_right d twoPow).trans eq.ge
  have variableMem : d∈highVariable y := by
    simp only [highOdds,mem_insert,mem_singleton] at dm
    rcases dm with h|h|h|h|h|h|h|h|h|h
    all_goals try (solve | exfalso; apply fixed; simp [h,highMultipliers])
    all_goals try (solve | simp [h,highVariable])
    all_goals rcases row with u|u|u|u|u
    all_goals try (solve | exfalso; apply fixed; simp [h,u,highMultipliers])
    all_goals try (solve | simp [h,u,highVariable])
    omega
  refine ⟨variableMem,?_⟩
  have floor : 25000 ≤ d := by
    simp only [highVariable,mem_insert,mem_singleton] at variableMem
    rcases variableMem with e|e|e|e|e <;> omega
  by_contra! ge
  have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (show 11 ≤ i by omega)) floor
  rw [←eq] at h
  norm_num at h
  omega

/-- Under the actual hypotheses only y remains as a variable in the row
describing r. The bounds on i keep each list finite for each fixed y. -/
theorem actual {n y z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne : y≠z) (yl : 25000 ≤ y)
    (branch : (z=65537 ∧ 40423 ≤ y) ∨ (167772161 ≤ z ∧ z%3=2))
    (a48 : 48 ≤ n.factorization 2) (known : core ⊆ ordinary n {y,z})
    (small : ∀p∈ordinary n {y,z},p<49468 → p∈core) :
    ∃q∈ordinary n {y,z}\core,∃r∈ordinary n {y,z}\insert q core,
      q<r ∧ (∀s∈ordinary n {y,z}\core,q ≤ s) ∧ (∀s∈ordinary n {y,z}\insert q core,r ≤ s) ∧
      ∃i:ℕ,0 < i ∧ ∃d:ℕ,r+1=2^i*d ∧
        (if z=65537 then ((d,r)∈lowRows ∨ (d∈lowVariable y ∧ i ≤ 5))
          else ((d,r)∈highRows ∨ (d∈highVariable y ∧ i ≤ 10))) := by
  obtain ⟨q,qm,r,rm,qr,_,cap,qmin,rmin,row,⟨i,ip,d,dm,eq⟩,_⟩ :=
    FermatTwelfthCandidatePair.pair hn two spec ne yl branch a48 known small
  have qp := (prime (mem_sdiff.mp qm).1).1
  have rp := (prime (mem_sdiff.mp rm).1).1
  have out : r∈ordinary n {y,z}\core :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp rm).1,fun h => (mem_sdiff.mp rm).2 (mem_insert_of_mem h)⟩
  have res := FermatEleventhBoundary.residue hn two spec known r out
  have lowY : z=65537 → 40423 ≤ y := by rcases branch with h|h <;> omega
  have qlo := FermatTwelfthAbundance.first_floor ((spec y).mp (by simp)).1 qp yl lowY row
  refine ⟨q,qm,r,rm,qr,qmin,rmin,i,ip,d,eq,?_⟩
  by_cases lowZ : z=65537
  · subst z
    simp only [if_true] at dm qlo ⊢
    exact low_list rp res (lowY rfl) qlo qr cap row ip dm eq
  · simp only [lowZ,if_false] at dm qlo ⊢
    exact high_list rp res yl qlo qr (by simpa [FermatTwelfthActual.limit,lowZ] using cap) row ip dm eq

end FermatTwelfthOneParameter

namespace FermatTwelfthOneParameter
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatTwelfthCandidates FermatTwelfthFixedRows

theorem classify {n y z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne : y≠z) (yl : 25000 ≤ y)
    (branch : (z=65537 ∧ 40423 ≤ y) ∨ (167772161 ≤ z ∧ z%3=2))
    (a48 : 48 ≤ n.factorization 2) (known : core ⊆ ordinary n {y,z})
    :
    ∃q∈ordinary n {y,z}\core,∃r∈ordinary n {y,z}\insert q core,
      q<r ∧ (∀s∈ordinary n {y,z}\core,q ≤ s) ∧ (∀s∈ordinary n {y,z}\insert q core,r ≤ s) ∧
      ∃i:ℕ,0 < i ∧ ∃d:ℕ,r+1=2^i*d ∧
        (if z=65537 then ((d,r)∈lowRows ∨ (d∈lowVariable y ∧ i ≤ 5))
          else ((d,r)∈highRows ∨ (d∈highVariable y ∧ i ≤ 10))) :=
  actual hn two spec ne yl branch a48 known (FermatCoreGap.gap hn spec known)

end FermatTwelfthOneParameter
