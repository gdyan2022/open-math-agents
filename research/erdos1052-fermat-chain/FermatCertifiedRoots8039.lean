import BinaryFixedPool8039LargeComplete
import BinarySource8039Orders0
import BinarySource8039Orders1
import FermatFixed8039RankCount
import FermatFixed8039Nine

/-! The three source components force many distinct ordinary primes above the first cutoff. -/
namespace FermatCertifiedRoots8039
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open FermatFixed8039Phase (y)
open FermatActualExterior FermatOddSources
open EarlierPairArithmetic.FermatBand7933
open FermatFixed8039DivisorCount (oddPart)
open FermatFixedPool8039Large (w)
open FermatSource8039Binary (group0 group1 exclude0 exclude1)
private theorem residue {n x M p : ℕ} (good : FermatFixed8039Rows.Good n x M) (pr : p.Prime)
    (odd : p≠2) (dv : p∣shift n x) : p∈outside n y ∧ M∣p-1 := by
  obtain ⟨_,_,eq,all,_⟩:=good
  rw [eq] at dv
  have prod := (pr.dvd_mul.mp dv).resolve_left (fun t=>odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp t))
  obtain ⟨q,hq,dq⟩:=(Prime.dvd_finsetProd_iff pr.prime (fun j : ℕ=>j)).mp prod
  obtain rfl := (Nat.prime_dvd_prime_iff_eq pr (Nat.prime_of_mem_primeFactors hq)).mp dq
  exact all _ hq

set_option maxRecDepth 8192 in
theorem cut {n m p:ℕ} (h:Branch n y m) (mem:p∈ordinary n {65537,y})
    (cap:p≤100000000000000) : ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537:=by
  obtain ⟨pr,odd⟩:=prime mem
  have cover (pm:p∈outside n y):p∈w.pool:=FermatFixedPool8039Large.pool h p pm cap
  have impossible : ∀q∈w.pool,¬6144∣q-1:=by decide +kernel
  obtain ⟨yr,zr⟩:=FermatFixed8039Rows.rows h
  refine ⟨?_,fun hit=>(impossible p (cover (residue yr pr odd hit).1))
    ((by decide : 6144∣393216).trans (residue yr pr odd hit).2),
    fun hit=>(impossible p (cover (residue zr pr odd hit).1)) (residue zr pr odd hit).2⟩
  intro hit
  have out:p∈outside n y:=mem_sdiff.mpr ⟨mem,fun c=>base_free h c hit⟩
  have fresh:p≠65537:=fun e=>(mem_filter.mp mem).2 (by simp [e])
  have mod:=FermatBinaryCongruences.other_residue h pr fresh hit (fun minor _=>False.elim ((by decide : ¬y%3=2) minor))
  have all : ∀q∈w.pool,q%192=1 → q∈group0 ∨ q∈group1 := by decide +kernel
  exact (all p (cover out) mod).elim (fun a=>exclude0 h pr a hit) (fun a=>exclude1 h pr a hit)

theorem budget {n m W:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (off:∀p∈ordinary n {65537,y},p≤W → ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537) :
    m.divisors.card+(oddPart (n.factorization y)).divisors.card+
      (oddPart (n.factorization 65537)).divisors.card+3≤((outside n y).filter (fun p=>W<p)).card:=by
  have b:=FermatFixed8039RankCount.count h bad
  have f:=FermatFixed8039LayerBonus.above h off
  omega

theorem count {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    9≤((outside n y).filter (fun p=>100000000000000<p)).card ∧
    m.divisors.card+(oddPart (n.factorization y)).divisors.card+
      (oddPart (n.factorization 65537)).divisors.card+3≤((outside n y).filter (fun p=>100000000000000<p)).card:=
  ⟨FermatFixed8039Nine.nine h bad (fun _=>cut h),budget h bad (fun _=>cut h)⟩
end FermatCertifiedRoots8039
#print axioms FermatCertifiedRoots8039.cut
#print axioms FermatCertifiedRoots8039.budget
#print axioms FermatCertifiedRoots8039.count
