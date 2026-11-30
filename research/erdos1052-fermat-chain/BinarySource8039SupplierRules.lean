import BinarySource8039Data
import FermatFixed8039SourceRows
import FermatFixed8039Incoming
import FermatFixed8039Rows

/-! The three nonsimple prime-power components supply no ordinary prime
outside the core up to the indicated cutoff. Every such prime has a unique
ordinary supplier, and repeatedly taking suppliers passes the cutoff. -/
namespace FermatSource8039Rules
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open FermatActualExterior FermatOddSources
open EarlierPairArithmetic.FermatBand7933
open FermatFixed8039Phase (y)
open FermatFixed8039SourceRows (batch)

private theorem residue {n x M p : ℕ} (good : FermatFixed8039Rows.Good n x M) (pr : p.Prime)
    (odd : p≠2) (dv : p∣shift n x) : p∈outside n y ∧ M∣p-1 := by
  obtain ⟨_,_,eq,all,_⟩:=good
  rw [eq] at dv
  have prod := (pr.dvd_mul.mp dv).resolve_left (fun t=>odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp t))
  obtain ⟨q,hq,dq⟩:=(Prime.dvd_finsetProd_iff pr.prime (fun j : ℕ=>j)).mp prod
  obtain rfl := (Nat.prime_dvd_prime_iff_eq pr (Nat.prime_of_mem_primeFactors hq)).mp dq
  exact all _ hq

def Covered := ∀{n m : ℕ}, Branch n y m → ∀p∈outside n y,p≤1000000000000000000 → p∈FermatSource8039Window.w.pool
def BinaryOff := ∀{n m p : ℕ}, Branch n y m → p∈outside n y → p≤1000000000000000000 → ¬p∣seed n
variable (covered : Covered) (offB : BinaryOff)
include covered offB

set_option maxRecDepth 14000 in
theorem sources {n m p : ℕ} (h : Branch n y m) (mem : p∈outside n y) (cap : p≤1000000000000000000) :
    (¬p∣seed n) ∧ (¬p∣shift n y) ∧ (¬p∣shift n 65537) := by
  have ord:=(mem_sdiff.mp mem).1
  obtain ⟨pr,odd⟩:=prime ord
  have present:=covered h p mem cap
  have cover : ∀q∈FermatSource8039Window.w.pool, 6144∣q-1 → q∈batch := by decide +kernel
  have off:=FermatFixed8039SourceRows.excluded h p
  obtain ⟨yr,zr⟩:=FermatFixed8039Rows.rows h
  refine ⟨offB h mem cap,?_,?_⟩
  · intro hit
    have row:=cover p present ((by decide : 6144∣393216).trans (residue yr pr odd hit).2)
    exact (off row).1 hit
  · intro hit
    exact (off (cover p present (residue zr pr odd hit).2)).2 hit

theorem all_sources {n m p : ℕ} (h : Branch n y m) (ord : p∈ordinary n {65537,y}) (cap : p≤1000000000000000000) :
    (¬p∣seed n) ∧ (¬p∣shift n y) ∧ (¬p∣shift n 65537) := by
  by_cases inCore : p∈core
  · obtain ⟨pr,odd⟩:=prime ord
    have off : p∉outside n y := fun hp=>(mem_sdiff.mp hp).2 inCore
    have fresh : p≠65537 := fun e=>(mem_filter.mp ord).2 (by simp [e])
    obtain ⟨yr,zr⟩:=FermatFixed8039Rows.rows h
    refine ⟨?_,fun hit=>off (residue yr pr odd hit).1,fun hit=>off (residue zr pr odd hit).1⟩
    intro hit
    have mod:=FermatBinaryCongruences.other_residue h pr fresh hit (fun minor _=>False.elim ((by decide : ¬y%3=2) minor))
    exact (show ∀q∈core,q%192≠1 by decide +kernel) p inCore mod
  · exact sources covered offB h (mem_sdiff.mpr ⟨ord,inCore⟩) cap

theorem supplier {n m q : ℕ} (h : Branch n y m) (mem : q∈outside n y) (cap : q≤1000000000000000000) :
    ∃!p : ℕ,p∈ordinary n {65537,y} ∧ q∣p+1 := by
  obtain ⟨b,z,w⟩:=sources covered offB h mem cap
  exact FermatFixed8039Incoming.ordinary_parent h (mem_sdiff.mp mem).1 b z w

def edge (n q p : ℕ) : Prop := p∈outside n y ∧ q<p ∧ q∣p+1

private theorem step {n m q : ℕ} (h : Branch n y m) (mem : q∈outside n y) (cap : q≤1000000000000000000) :
    ∃p,edge n q p := by
  obtain ⟨p,⟨pm,dv⟩,_⟩:=supplier covered offB h mem cap
  obtain ⟨qp,q2⟩:=prime (mem_sdiff.mp mem).1
  obtain ⟨pp,p2⟩:=prime pm
  have qpos:=qp.two_le
  have po:=pp.odd_of_ne_two p2
  have qo:=qp.odd_of_ne_two q2
  have lt : q<p := by
    obtain ⟨k,kd⟩:=dv
    have low : 2≤k := by
      by_contra! small
      rcases (show k=0 ∨ k=1 by omega) with a|a
      · rw [a,mul_zero] at kd; omega
      · rw [a,mul_one] at kd; obtain ⟨u,eu⟩:=po; obtain ⟨v,ev⟩:=qo; omega
    have le:=Nat.mul_le_mul_left q low
    rw [Nat.mul_two,←kd] at le
    omega
  have qlo : 49468≤q := by
    have absent := (mem_sdiff.mp mem).2
    by_contra! small
    have rev : ({65537,y}:Finset ℕ)={y,65537} := pair_comm _ _
    exact absent (FermatCoreGap.gap h.perfect (rev ▸ h.repeats) (rev ▸ base h) q (rev ▸ (mem_sdiff.mp mem).1) small)
  have coreBound : ∀s∈core, s<49468 := by decide +kernel
  exact ⟨p,mem_sdiff.mpr ⟨pm,fun c=>by have :=coreBound p c; omega⟩,lt,dv⟩

theorem chain {n m q : ℕ} (h : Branch n y m) (mem : q∈outside n y) (cap : q≤1000000000000000000) :
    ∃r : ℕ,1000000000000000000<r ∧ Relation.TransGen (edge n) q r := by
  let B:ℕ:=1000000000000000000
  have aux (i : ℕ) : ∀s∈outside n y, s≤B → B-s=i → ∃r, B<r ∧ Relation.TransGen (edge n) s r := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro s sm sb eq
      obtain ⟨p,ep⟩:=step covered offB h sm sb
      by_cases pb : p≤B
      · have d : B-p < i := by have lt : s<p := ep.2.1; omega
        obtain ⟨r,rb,path⟩:=ih _ d p ep.1 pb rfl
        exact ⟨r,rb,Relation.TransGen.head ep path⟩
      · exact ⟨p,by omega,Relation.TransGen.single ep⟩
  exact aux _ q mem cap rfl
end FermatSource8039Rules
