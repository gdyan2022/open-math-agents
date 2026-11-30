import FermatCertifiedRoots18
import FermatFixed8039DoubleLayers
import FermatTenEquality8039

/-! At the wide cutoff, the odd parts of the repeated exponents and the
binary multiplier bound the number of large ordinary prime factors. -/
namespace FermatLargeWindowMultiplicity
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatOddSources
open FermatFixed8039DivisorCount
open FermatFixed8039Phase (y)
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

abbrev W : ℕ := 1000000000000000000

theorem count {n m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    m.divisors.card+2*(oddPart (n.factorization y)).divisors.card+
      (oddPart (n.factorization 65537)).divisors.card+3 ≤ ((outside n y).filter (fun p=>W<p)).card:=by
  let pool:=FermatSource8039Window.w.pool
  have cov:∀p∈ordinary n {65537,y}, p≤W → p∈core∪pool.toFinset:=by
    intro p pm cap
    by_cases mem:p∈core
    · exact mem_union_left _ mem
    · exact mem_union_right _ (List.mem_toFinset.mpr (FermatSource8039Window.complete h p (mem_sdiff.mpr ⟨pm,mem⟩) cap))
  have size:(core∪pool.toFinset).card ≤ 1087:=by
    have a:core.card=10:=by decide +kernel
    have b:pool.length=1077:=by decide +kernel
    have:=card_union_le core pool.toFinset
    have:=List.toFinset_card_le pool
    omega
  have layers:=FermatFixed8039DoubleLayers.count (W:=W) (L:=60) h (fun _=>FermatSource8039.all_sources h)
    cov size (by decide) (by decide)
  have bin:=FermatFixed8039RankCount.count h bad
  omega

theorem extremal {n m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    (m ≠ 8039*y → 12 ≤ ((outside n y).filter (fun p=>W<p)).card) ∧
    (((outside n y).filter (fun p=>W<p)).card ≤ 10 →
      n.factorization 2=198529729136 ∧ oddPart (n.factorization y)=1 ∧ oddPart (n.factorization 65537)=1):=by
  apply FermatTenEquality8039.minimal h bad
  exact FermatTenEquality8039.bound (K:=1077) (L:=60) FermatSource8039Window.w.pool h bad
    (fun _=>FermatSource8039.all_sources h) (FermatSource8039Window.complete h)
    (by decide +kernel) (by decide) (by decide)
end FermatLargeWindowMultiplicity
#print axioms FermatLargeWindowMultiplicity.count
#print axioms FermatLargeWindowMultiplicity.extremal
