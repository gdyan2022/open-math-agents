import BinaryIndexAlternatives

/-! The three chains on the ordinary core of the 7933 and 19423 family.
The core and the ordinary gap are due to @jaredsaintaubin. We use the
uniqueness and square-exclusion conclusions of Adam Carter's path bound.
The bounds below concern the first ordinary prime above a core endpoint. -/
namespace FermatEleventhFront
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatExterior EarlierPairArithmetic.FermatActualExterior
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)

theorem core_paths :
    core.biUnion (fun p => ((p+1).primeFactors.erase 2).image (fun r => (p,r))) =
      {(5,3),(19,5),(607,19),(19423,607),(223,7),(3967,31),(7933,3967)} ∧
    frontier core = front := by decide +kernel

/-- The pair stores the complete odd part of p+1 and the possible prime p. -/
def table : Finset (ℕ×ℕ) :=
  {(223,1783),(7933,63463),(19423,155383),(7933,1015423),(4331329,8662657)}

private def compositeWitnesses : Finset ℕ := {5,11,13,17}

private theorem finite_table : ∀ D ∈ front.powerset, ∀ k : Fin 24,
    let d := ∏r∈D,r
    let p := 2^k.val*d-1
    0<k.val → D.Nonempty → p≤10000000 → p%3=1 →
    (d,p)∈table ∨ ∃f∈compositeWitnesses, 1<f ∧ f<p ∧ f∣p := by decide +kernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052
  (pairPrime155383 pairPrime1015423 pairPrime8662657) in
theorem primes_in_table : ∀ row∈table, row.2.Prime := by
  intro row mem
  simp only [table, mem_insert, mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · exact pairPrime155383
  · exact pairPrime1015423
  · exact pairPrime8662657

private theorem small_other {p c r : ℕ} (cp : c.Prime) (rp : r.Prime)
    (c2 : c≠2) (r2 : r≠2) (low : 223≤c) (cmax : c≤19423)
    (cd : c∣p+1) (rd : r∣p+1) (even : 2∣p+1) (cap : p≤10000000) : r≤22421 := by
  by_cases same : r=c
  · omega
  have tc := ((Nat.coprime_primes Nat.prime_two cp).mpr c2.symm).mul_dvd_of_dvd_of_dvd even cd
  have cop := ((Nat.coprime_primes Nat.prime_two rp).mpr r2.symm).mul_left
    ((Nat.coprime_primes cp rp).mpr (Ne.symm same))
  have both := cop.mul_dvd_of_dvd_of_dvd tc rd
  have le := Nat.le_of_dvd (Nat.succ_pos p) both
  have bound := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 low)
  omega

/-- All odd factors of a bounded first extension lie among the three endpoints,
and they each occur once. In particular no assumption on the parity of either
exceptional exponent is needed here. -/
theorem decomposition {n p c : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (spec : ∀q:ℕ,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (large : ∀q∈S,22421<q) (base : core⊆ordinary n S)
    (gap : ∀q∈ordinary n S,q≤22421 → q∈core)
    (pm : p∈ordinary n S) (out : p∉core) (cap : p≤10000000)
    (cm : c∈front) (cd : c∣p+1) :
    let D := (p+1).primeFactors.erase 2
    c∈D ∧ D⊆front ∧ (∀r∈D,(p+1).factorization r=1) ∧
      p+1=2^(p+1).factorization 2 * ∏r∈D,r := by
  let P := ordinary n S
  let D := (p+1).primeFactors.erase 2
  have E := balance hn two spec
  obtain ⟨cl,_,unique,_,_,square,_,_⟩ := facts
    (fun q (mq:q∈P)=>prime mq) (fun _ pr dv=>kernel (fun q mq=>((spec q).mp mq).1) pr dv) E
  obtain ⟨pp,p2⟩ := prime pm
  have even := (pp.odd_of_ne_two p2).add_one.two_dvd
  have ccore := (by decide : front ⊆ core) cm
  obtain ⟨cp,c2⟩ := prime (base ccore)
  have range := (by decide : ∀u∈front,223≤u ∧ u≤19423) c cm
  have m2 : 2∈(p+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,Nat.succ_ne_zero p⟩
  have mc : c∈D := mem_erase.mpr ⟨c2,Nat.mem_primeFactors.mpr ⟨cp,cd,Nat.succ_ne_zero p⟩⟩
  have control (r : ℕ) (mr : r∈D) : r∈front ∧ (p+1).factorization r=1 := by
    have rf := mem_of_mem_erase mr
    have rp := Nat.prime_of_mem_primeFactors rf
    have r2 := ne_of_mem_erase mr
    have rd := Nat.dvd_of_mem_primeFactors rf
    have small := small_other cp rp c2 r2 range.1 range.2 cd rd even cap
    have away : r∉S := fun ms => (not_lt_of_ge small) (large r ms)
    have original := gap r (cl r rp r2 away p pm rd) small
    have exposed : r∈frontier core := by
      refine mem_filter.mpr ⟨original,?_⟩
      intro v mv dv
      exact out ((unique r rp r2 away p pm v (base mv) rd dv).symm ▸ mv)
    have pos : 0<(p+1).factorization r := rp.factorization_pos_of_dvd (Nat.succ_ne_zero p) rd
    have upper : (p+1).factorization r<2 := by
      by_contra! ge
      have sq := (rp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr ge
      exact square r rp r2 away p pm (by simpa [pow_two] using sq)
    exact ⟨core_paths.2 ▸ exposed, by omega⟩
  refine ⟨mc, fun r mr=>(control r mr).1,fun r mr=>(control r mr).2,?_⟩
  calc p+1 = ∏r∈(p+1).primeFactors,r^(p+1).factorization r :=
         Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
       _ = 2^(p+1).factorization 2 * ∏r∈D,r^(p+1).factorization r :=
         (mul_prod_erase _ (fun r=>r^(p+1).factorization r) m2).symm
       _ = _ := by
         congr 1
         exact prod_congr rfl (fun r mr=>by rw [(control r mr).2,pow_one])

theorem classify {p c : ℕ} {D : Finset ℕ} (pp : p.Prime) (p2 : p≠2)
    (cap : p≤10000000) (res : p%3=1) (mc : c∈D) (incl : D⊆front)
    (fac : p+1=2^(p+1).factorization 2 * ∏r∈D,r) :
    ((∏r∈D,r),p)∈table := by
  let k := (p+1).factorization 2
  have even := (pp.odd_of_ne_two p2).add_one.two_dvd
  have kp : 0<k := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) even
  have dp : 0<∏r∈D,r := prod_pos (fun r mr=>(by decide : ∀q∈front,0<q) r (incl mr))
  have small : k<24 := by
    by_contra! ge
    have b := (Nat.pow_le_pow_right (by decide : 0<2) ge).trans
      (Nat.le_mul_of_pos_right (2^k) dp)
    change 2^24 ≤ 2^(p+1).factorization 2 * ∏r∈D,r at b
    rw [←fac] at b
    norm_num at b
    omega
  have h := finite_table D (mem_powerset.mpr incl) ⟨k,small⟩
  change 0<k → D.Nonempty → 2^k*(∏r∈D,r)-1≤10000000 →
    (2^k*(∏r∈D,r)-1)%3=1 → ((∏r∈D,r),2^k*(∏r∈D,r)-1)∈table ∨
      ∃f∈compositeWitnesses,1<f ∧ f<2^k*(∏r∈D,r)-1 ∧ f∣2^k*(∏r∈D,r)-1 at h
  have eq : 2^k*(∏r∈D,r)-1=p := by change 2^(p+1).factorization 2*(∏r∈D,r)-1=p; omega
  rw [eq] at h
  rcases h kp ⟨c,mc⟩ cap res with yes|⟨f,_,one,lt,dv⟩
  · exact yes
  · rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega

def lower (c : ℕ) := if c=7933 then 1015423 else 8662657

/-- This is the individual-edge hypothesis of FermatExterior.upper for C=core. -/
theorem edge {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀q:ℕ,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (large : ∀q∈S,22421<q) (base : core⊆ordinary n S)
    (gap : ∀q∈ordinary n S,q≤200000 → q∈core)
    (res : ∀q∈ordinary n S,q∉core → q%3=1) :
    ∀p∈ordinary n S,p∉core → ∀c∈frontier core,c∣p+1 → lower c≤p := by
  intro p pm out c cf cd
  by_cases cap : p≤10000000
  · have cm : c∈front := core_paths.2 ▸ cf
    obtain ⟨mc,sub,_,fac⟩ := decomposition hn two spec large base
      (fun q mq le=>gap q mq (by omega)) pm out cap cm cd
    have row := classify (prime pm).1 (prime pm).2 cap (res p pm out) mc sub fac
    have floor : 200000<p := by by_contra! le; exact out (gap p pm le)
    have cert : ∀t∈table,∀v∈front,v∣t.2+1 → 200000<t.2 → lower v≤t.2 := by decide +kernel
    exact cert _ row c cm cd floor
  · unfold lower
    split <;> omega

/-- A least-choice path cannot assign the double extension 8662657 to 19423.
The smaller possible child 223 is an ordinary core prime. -/
theorem least_19423 {p d : ℕ} (row : (d,p)∈table) (lo : 200000<p) (cd : 19423∣p+1)
    (least : 223∣p+1 → 19423≤223) : False := by
  have cert : ∀t∈table,200000<t.2 → 19423∣t.2+1 → 223∣t.2+1 := by decide +kernel
  have := least (cert _ row lo cd)
  omega

end FermatEleventhFront

/-! The last small extension in the exact five-row table is 155383.
Once it is absent, the same three boundary estimates apply. -/
namespace FermatEleventhFront
open EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatExterior EarlierPairArithmetic.FermatActualExterior

theorem edge155383 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (spec : ∀q:ℕ,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (large : ∀q∈S,22421<q) (base : core⊆ordinary n S)
    (gap : ∀q∈ordinary n S,q≤155383 → q∈core)
    (res : ∀q∈ordinary n S,q∉core → q%3=1) :
    ∀p∈ordinary n S,p∉core → ∀c∈frontier core,c∣p+1 → lower c≤p := by
  intro p pm out c cf cd
  by_cases cap : p≤10000000
  · have cm : c∈front := core_paths.2 ▸ cf
    obtain ⟨mc,sub,_,fac⟩ := decomposition hn two spec large base
      (fun q mq le=>gap q mq (by omega)) pm out cap cm cd
    have row := classify (prime pm).1 (prime pm).2 cap (res p pm out) mc sub fac
    have floor : 155383<p := by by_contra! le; exact out (gap p pm le)
    have cert : ∀t∈table,∀v∈front,v∣t.2+1 → 155383<t.2 → lower v≤t.2 := by decide +kernel
    exact cert _ row c cm cd floor
  · unfold lower
    split <;> omega

theorem least19423_155383 {p d : ℕ} (row : (d,p)∈table) (lo : 155383<p) (cd : 19423∣p+1)
    (least : 223∣p+1 → 19423≤223) : False := by
  have cert : ∀t∈table,155383<t.2 → 19423∣t.2+1 → 223∣t.2+1 := by decide +kernel
  have := least (cert _ row lo cd)
  omega

end FermatEleventhFront

/-! Classify the least new ordinary prime, conditional on the indicated upper
bound. Its odd divisors from the ordinary support are already present in the
ten-prime core. A repeated divisor must use almost the entire size budget. -/
namespace FermatEleventhChoices
open Finset FermatEleventhFront EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatExterior
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts two_mul_le)

private theorem repeated {p y : ℕ} (yp : y.Prime) (ylo : 25000≤y)
    (even : 2∣p+1) (d : y∣p+1) (cap : p≤177481) (res : p%3=1) :
    p=2*y-1 ∨ p=4*y-1 := by
  obtain ⟨k,eq⟩ := d
  have lim := Nat.mul_le_mul_right k ylo
  have kp : k≠0 := by intro bad; simp [bad] at eq
  have no : ¬2∣y := by
    intro dv
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two yp).mp dv
    omega
  have dv := (Nat.prime_two.dvd_mul.mp (eq ▸ even)).resolve_left no
  have cases : k=2 ∨ k=4 ∨ k=6 := by omega
  rcases cases with rfl|rfl|rfl <;> omega

private theorem mersenne {p k : ℕ} (lo : 49468≤p) (cap : p≤177481)
    (res : p%3=1) (eq : p+1=2^k) : p=131071 := by
  have lk : 16≤k := by
    by_contra! small
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show k≤15 by omega)
    rw [←eq] at le
    norm_num at le
    omega
  have uk : k≤17 := by
    by_contra! big
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show 18≤k by omega)
    rw [←eq] at le
    norm_num at le
    omega
  interval_cases k <;> norm_num at eq <;> omega

theorem classify_min {n y z p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (spec : ∀q:ℕ,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (pair : S={y,z}) (ylo : 25000≤y) (zcase : z=65537 ∨ 167772161≤z)
    (base : core⊆ordinary n S) (pm : p∈ordinary n S) (out : p∉core)
    (least : ∀q∈ordinary n S,q<p → q∈core)
    (lo : 49468≤p) (cap : p≤177481) (res : p%3=1) :
    p=63463 ∨ p=131071 ∨ p=155383 ∨ p=2*y-1 ∨ p=4*y-1 := by
  obtain ⟨pp,p2⟩ := prime pm
  have even := (pp.odd_of_ne_two p2).add_one.two_dvd
  have ym : y∈S := by simp [pair]
  by_cases dy : y∣p+1
  · exact Or.inr (Or.inr (Or.inr (repeated ((spec y).mp ym).1 ylo even dy cap res)))
  have nz : ¬z∣p+1 := by
    intro dz
    rcases zcase with rfl|high
    · have both := (by decide : Nat.Coprime 2 65537).mul_dvd_of_dvd_of_dvd even dz
      omega
    · have := Nat.le_of_dvd (Nat.succ_pos p) dz
      omega
  let P := ordinary n S
  let D := (p+1).primeFactors.erase 2
  have m2 : 2∈(p+1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,Nat.succ_ne_zero p⟩
  have E := balance hn two spec
  obtain ⟨closure,_,unique,_,_,square,_,_⟩ := facts
    (fun q (mq:q∈P)=>prime mq) (fun _ pr dv=>kernel (fun q mq=>((spec q).mp mq).1) pr dv) E
  have control (r : ℕ) (mr : r∈D) : r∈front ∧ (p+1).factorization r=1 := by
    have rf := mem_of_mem_erase mr
    have rp := Nat.prime_of_mem_primeFactors rf
    have r2 := ne_of_mem_erase mr
    have rd := Nat.dvd_of_mem_primeFactors rf
    have rs : r∉S := by
      rw [pair,mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact dy rd
      · exact nz rd
    have rr := closure r rp r2 rs p pm rd
    have bound := two_mul_le rp r2 pp p2 rd
    have rm := least r rr (by have := rp.two_le; omega)
    have exposed : r∈frontier core := by
      refine mem_filter.mpr ⟨rm,?_⟩
      intro v mv dv
      exact out ((unique r rp r2 rs p pm v (base mv) rd dv).symm ▸ mv)
    have pos : 0<(p+1).factorization r := rp.factorization_pos_of_dvd (Nat.succ_ne_zero p) rd
    have upper : (p+1).factorization r<2 := by
      by_contra! ge
      have sq := (rp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr ge
      exact square r rp r2 rs p pm (by simpa [pow_two] using sq)
    exact ⟨core_paths.2 ▸ exposed,by omega⟩
  have fac : p+1=2^(p+1).factorization 2*∏r∈D,r := by
    calc p+1 = ∏r∈(p+1).primeFactors,r^(p+1).factorization r :=
            Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
         _ = 2^(p+1).factorization 2 * ∏r∈D,r^(p+1).factorization r :=
            (mul_prod_erase _ (fun r=>r^(p+1).factorization r) m2).symm
         _ = _ := by
            congr 1
            exact prod_congr rfl (fun r mr=>by rw [(control r mr).2,pow_one])
  by_cases any : D.Nonempty
  · obtain ⟨c,mc⟩ := any
    have row := FermatEleventhFront.classify pp p2 (by omega) res mc (fun r mr=>(control r mr).1) fac
    have choices : ∀v∈table,49468≤v.2 → v.2≤177481 → v.2=63463 ∨ v.2=155383 := by decide +kernel
    rcases choices _ row lo cap with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · rw [not_nonempty_iff_eq_empty.mp any,prod_empty,mul_one] at fac
    exact Or.inr (Or.inl (mersenne lo cap res fac))

end FermatEleventhChoices
