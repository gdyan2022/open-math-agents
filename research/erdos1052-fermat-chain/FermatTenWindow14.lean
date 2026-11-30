import FermatCertifiedRoots8039
import FermatFixed8039UnconditionalTen

/-! Convert a finite list of possible ordinary primes and a source cutoff
into a bound of ten ordinary prime divisors above that cutoff. -/
namespace FermatTenWindow14
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatOddSources
open FermatFixed8039Phase (y)
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

theorem apply_window {n m W K L:ℕ} (pool:List ℕ) (h:Branch n y m) (bad:¬Squarefree (seed n))
    (off:∀p∈ordinary n {65537,y},p≤W → ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537)
    (all:∀p∈outside n y,p≤W → p∈pool) (small:pool.length≤K) (bits:W≤2^L)
    (cap:(10+K)*L≤1300000) : 10≤((outside n y).filter (fun p=>W<p)).card:=by
  apply FermatFixed8039UnconditionalTen.ten (S:=core∪pool.toFinset) h bad off _ _ bits cap
  · intro p pm limit
    by_cases c:p∈core
    · exact mem_union_left _ c
    · exact mem_union_right _ (List.mem_toFinset.mpr (all p (mem_sdiff.mpr ⟨pm,c⟩) limit))
  · have cs:core.card=10:=by decide +kernel
    have sz:=card_union_le core pool.toFinset
    have bound:=List.toFinset_card_le pool
    omega

theorem count {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    10≤((outside n y).filter (fun p=>100000000000000<p)).card:=
  apply_window (K:=191) (L:=47) FermatFixedPool8039Large.w.pool h bad
    (fun _=>FermatCertifiedRoots8039.cut h) (FermatFixedPool8039Large.pool h)
    (by decide +kernel) (by decide) (by decide)
end FermatTenWindow14
#print axioms FermatTenWindow14.apply_window
#print axioms FermatTenWindow14.count
