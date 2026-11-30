import FermatWindowRankByMass
import FermatPureWindowDenominator
import FermatFixed8039Higher

/-! Reduced ordinary-prefix denominators and the global lower bound for
the size of the integer give 27, 27 and 26 ordinary primes beyond the
three finite windows. -/
namespace FermatMassThreeWindows
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatWindowRankByPrefix
open FermatFixed8039Phase (y)
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

theorem bounded {n m W J K L:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (low:19423≤W) (high:W≤1000000000000000000) (bits:W≤2^L)
    (size:(FermatPureWindowDenominator.pure.filter (·≤W)).card≤K) (scale:2*(J+2)≤2^6)
    (room:1087*L+(L*K+6)*(2^(J+2)-1)≤3*198529729136+34-(1087+J)) :
    J≤(far n y W).card:=by
  have a:198529729136≤n.factorization 2:=by
    by_contra! small
    exact bad (FermatLastBinaryPeriod.squarefree_below h small)
  have sub:smallPrimes n y W⊆core∪FermatSource8039Window.w.pool.toFinset:=by
    intro p hp
    obtain ⟨pm,pw⟩:=mem_filter.mp hp
    by_cases mc:p∈core
    · exact mem_union_left _ mc
    · exact mem_union_right _ (List.mem_toFinset.mpr
        (FermatSource8039Window.complete h p (mem_sdiff.mpr ⟨pm,mc⟩) (pw.trans high)))
  have num:(smallPrimes n y W).card≤1087:=by
    have c:core.card=10:=by decide +kernel
    have s:FermatSource8039Window.w.pool.length≤1077:=by decide +kernel
    have := List.toFinset_card_le FermatSource8039Window.w.pool
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  have ey:Even (n.factorization y):=even_iff_two_dvd.mpr
    ((by decide : 2∣65536).trans (FermatFixed8039Higher.partner_phase h))
  have ez:Even (n.factorization 65537):=even_iff_two_dvd.mpr
    ((by decide : 2∣1024).trans (FermatFixed8039Higher.fixed_phase h))
  apply FermatWindowRankByMass.reduced h (by decide) ey ez low
    (FermatPureWindowDenominator.reduced h (by omega) high size bits) num bits scale
  omega

theorem at14 {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    27≤(far n y 100000000000000).card:=
  bounded (K:=17) (L:=47) h bad (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

theorem at3e15 {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    27≤(far n y 3000000000000000).card:=
  bounded (K:=18) (L:=52) h bad (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

theorem at18 {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    26≤(far n y 1000000000000000000).card:=
  bounded (K:=26) (L:=60) h bad (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

end FermatMassThreeWindows
#print axioms FermatMassThreeWindows.bounded
#print axioms FermatMassThreeWindows.at14
#print axioms FermatMassThreeWindows.at3e15
#print axioms FermatMassThreeWindows.at18
