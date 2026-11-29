import BinaryIndexAlternatives
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-! The ordinary primes outside the binary component carry the missing
two-adic weight in the two-repeat branch. -/
namespace FermatOutsideWeight
open Finset FermatOddSources FermatActualExterior
def binary (n:ℕ) : ℕ := 2^(n.factorization 2)+1
def inside (n y z:ℕ) := (ordinary n {y,z}).filter (fun p=>p∣binary n)
def outside (n y z:ℕ) := (ordinary n {y,z}).filter (fun p=>¬p∣binary n)
def weight (n y z:ℕ) := ∑p∈outside n y z,(p+1).factorization 2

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

theorem balance {n y z:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∈n.primeFactors) (ne:y≠z)
    (spec:∀q:ℕ,q∈({y,z}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (ey:Even (n.factorization y)) (ez:Even (n.factorization z))
    (root:∀p∈inside n y z,p%4=1) :
    n.factorization 2=1+(inside n y z).card+weight n y z := by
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
  have binSum : ∑p∈inside n y z,F p=(inside n y z).card := by
    calc ∑p∈inside n y z,F p = ∑_p∈inside n y z,1 := by
            apply sum_congr rfl
            intro p mp
            rw [row (mem_filter.mp mp).1]
            exact val_one (by have:=root p mp; omega)
         _ = _ := by simp
  have outSum : ∑p∈outside n y z,F p=weight n y z := by
    apply sum_congr rfl
    exact fun p mp=>row (mem_filter.mp mp).1
  have split := sum_filter_add_sum_filter_not P (fun p=>p∣binary n) F
  change (∑p∈inside n y z,F p)+(∑p∈outside n y z,F p)=∑p∈P,F p at split
  rw [binSum,outSum] at split
  omega

theorem density {a h z:ℕ} {B:Finset ℕ} (a0:0 < a) (zp:z.Prime) (zd:z∣2^a+1)
    (absent:z∉B) (simple:∀p∈B,p.Prime ∧ p∣2^a+1 ∧ 2^h≤p) : h*B.card<a := by
  let D:=2^a+1
  have life : D≠0 := Nat.succ_ne_zero _
  have sub : insert z B ⊆ D.primeFactors := by
    intro p mp
    rcases mem_insert.mp mp with eq|inB
    · exact eq ▸ Nat.mem_primeFactors.mpr ⟨zp,zd,life⟩
    · exact Nat.mem_primeFactors.mpr ⟨(simple p inB).1,(simple p inB).2.1,life⟩
  have dv : (∏p∈insert z B,p)∣D := (prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd D)
  rw [prod_insert absent] at dv
  have top := Nat.le_of_dvd (Nat.pos_of_ne_zero life) dv
  have bottom : (2:ℕ)^(h*B.card)≤∏p∈B,p := by
    rw [pow_mul]
    simpa using (Finset.prod_le_prod' (s:=B) (fun p mp=>(simple p mp).2.2))
  have z2:=zp.two_le
  have mul:=Nat.mul_le_mul_right (∏p∈B,p) z2
  change z*(∏p∈B,p)≤2^a+1 at top
  have two : 2≤(2:ℕ)^a := by
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1≤a)
    simpa using this
  have lt : (2:ℕ)^(h*B.card)<2^a := by omega
  by_contra! before
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) before)) lt

end FermatOutsideWeight

/-! Bounds for the ordinary contribution outside the binary component.
The stronger root congruence is @jaredsaintaubin's merged arithmetic lemma. -/
namespace FermatOutsideBranches
open Finset FermatOutsideWeight FermatActualExterior FermatBand7933
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.Arithmetic (rootCongruence)

private theorem profile {n y z h k t:ℕ} (perfect:Erdos1052.IsUnitaryPerfect n)
    (ne:y≠z) (spec:∀q:ℕ,q∈({y,z}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (ey:Even (n.factorization y)) (ez:Even (n.factorization z))
    (a0:0<n.factorization 2) (k0:2≤k) (eq:n.factorization 2=2^k*t)
    (zd:z∣binary n) (floor:∀p∈inside n y z,2^h≤p) :
    n.factorization 2=1+(inside n y z).card+weight n y z ∧ h*(inside n y z).card<n.factorization 2 := by
  have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization perfect.2.ne').mpr a0,perfect.2.ne'⟩
  have root {p:ℕ} (mp:p∈inside n y z) : 4∣p-1 := by
    obtain ⟨pp,nt⟩:=prime (mem_filter.mp mp).1
    have d:= (mem_filter.mp mp).2
    change p∣2^n.factorization 2+1 at d
    rw [eq] at d
    exact (Nat.pow_dvd_pow 2 (by omega : 2≤k+2)).trans (rootCongruence pp nt k0 d)
  refine ⟨FermatOutsideWeight.balance perfect mem ne spec ey ez (fun p mp=>?_),?_⟩
  · have d:=root mp
    have pos:=(prime (mem_filter.mp mp).1).1.pos
    omega
  · apply density a0 ((spec z).mp (by simp)).1 zd
    · intro mz
      exact (mem_filter.mp (mem_filter.mp mz).1).2 (by simp)
    · intro p mp
      exact ⟨(prime (mem_filter.mp mp).1).1,(mem_filter.mp mp).2,floor p mp⟩

theorem low {n y m:ℕ} (perfect:Erdos1052.IsUnitaryPerfect n) (ne:y≠65537)
    (spec:∀q:ℕ,q∈({y,65537}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (ey:Even (n.factorization y)) (ez:Even (n.factorization 65537))
    (om:Odd m) (eq:n.factorization 2=16*m)
    (gap:∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) :
    n.factorization 2=1+(inside n y 65537).card+weight n y 65537 ∧
    15*(inside n y 65537).card<n.factorization 2 := by
  have eq' : n.factorization 2=2^4*m := eq
  have m0:=om.pos
  have zd:=om.nat_add_dvd_pow_add_pow ((2:ℕ)^16) 1
  rw [one_pow,←pow_mul] at zd
  rw [show (2:ℕ)^16+1=65537 by decide] at zd
  apply profile perfect ne spec ey ez (by omega) (by decide : 2≤4) eq' (by simpa only [binary,eq] using zd)
  intro p mp
  obtain ⟨pp,nt⟩:=prime (mem_filter.mp mp).1
  have ns : ¬p^2∣n := fun sq=>(mem_filter.mp (mem_filter.mp mp).1).2 ((spec p).mpr ⟨pp,nt,sq⟩)
  have pd:=Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp (mem_filter.mp mp).1).1)
  have binD: p∣2^(2^4*m)+1 := by simpa only [binary,eq'] using (mem_filter.mp mp).2
  have r:64∣p-1:=rootCongruence pp nt (by decide : 2≤4) binD
  have excluded : ∀q∈core,¬64∣q-1 := by decide
  by_contra! small
  exact excluded p (gap p pp nt pd ns (by norm_num at small; omega)) r

theorem high {n y z k t:ℕ} (perfect:Erdos1052.IsUnitaryPerfect n) (ne:y≠z)
    (spec:∀q:ℕ,q∈({y,z}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (ey:Even (n.factorization y)) (ez:Even (n.factorization z))
    (ot:Odd t) (k0:20≤k) (eq:n.factorization 2=2^k*t) (zd:z∣Nat.fermatNumber k)
    (small:∀p:ℕ,p.Prime → p∣binary n → p<10000000000 → p=z) :
    n.factorization 2=1+(inside n y z).card+weight n y z ∧
    max 33 (k+2)*(inside n y z).card<n.factorization 2 := by
  have d:=ot.nat_add_dvd_pow_add_pow ((2:ℕ)^(2^k)) 1
  rw [one_pow,←pow_mul] at d
  have a0:0<n.factorization 2:=eq ▸ Nat.mul_pos (Nat.two_pow_pos k) ot.pos
  apply profile perfect ne spec ey ez a0 (by omega : 2≤k) eq (by simpa only [binary,eq] using zd.trans d)
  intro p mp
  obtain ⟨pp,nt⟩:=prime (mem_filter.mp mp).1
  have div:p∣binary n:=(mem_filter.mp mp).2
  have nz : p≠z := fun e=>(mem_filter.mp (mem_filter.mp mp).1).2 (by simp [e])
  have lg:10000000000≤p:=by_contra fun h=>nz (small p pp div (Nat.lt_of_not_ge h))
  have cg:=rootCongruence pp nt (by omega : 2≤k) (by simpa only [binary,eq] using div : p∣2^(2^k*t)+1)
  have ord:=Nat.le_of_dvd (Nat.sub_pos_of_lt pp.one_lt) cg
  rcases le_total 33 (k+2) with h|h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; norm_num; omega

end FermatOutsideBranches
