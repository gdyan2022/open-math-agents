import FermatSmoothWindowRank

/-! Decimal cutoffs extending past the tabulated small-prime window. -/
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace FermatBeyondDecimalWindows
open FermatK4MultiplierWindow FermatBinaryPartition FermatFixed8039Phase FermatWindowRankByPrefix

theorem at30 {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) : 18≤(far n y (10^30)).card:=
  FermatSmoothWindowRank.threshold (I:=100) (J:=7) (K:=5) (L:=100) (C:=6) h bad
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem at60 {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) : 14≤(far n y (10^60)).card:=
  FermatSmoothWindowRank.threshold (I:=200) (J:=13) (K:=10) (L:=200) (C:=5) h bad
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem at100 {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) : 11≤(far n y (10^100)).card:=
  FermatSmoothWindowRank.threshold (I:=333) (J:=21) (K:=17) (L:=333) (C:=5) h bad
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem at300 {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) : 5≤(far n y (10^300)).card:=
  FermatSmoothWindowRank.threshold (I:=997) (J:=63) (K:=49) (L:=997) (C:=4) h bad
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem at500 {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) : 2≤(far n y (10^500)).card:=
  FermatSmoothWindowRank.threshold (I:=1661) (J:=104) (K:=81) (L:=1661) (C:=3) h bad
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FermatBeyondDecimalWindows
#print axioms FermatBeyondDecimalWindows.at30
#print axioms FermatBeyondDecimalWindows.at60
#print axioms FermatBeyondDecimalWindows.at100
#print axioms FermatBeyondDecimalWindows.at300
#print axioms FermatBeyondDecimalWindows.at500
