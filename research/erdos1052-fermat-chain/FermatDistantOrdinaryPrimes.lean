import FermatSmoothCountArithmetic

/-! Ordinary prime divisors above decimal cutoffs on the fixed branch. -/
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace FermatDistantOrdinaryPrimes
open FermatK4MultiplierWindow FermatBinaryPartition FermatFixed8039Phase FermatWindowRankByPrefix

theorem at30 {n m:ℕ} (h:Branch n y m) (b:¬Squarefree (seed n)) : 21≤(far n y (10^30)).card:=by
  apply FermatSmoothParityCount.threshold (L:=100) (J:=7) (K:=5) (H:=423) (C:=6) h b
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  rw [FermatSmoothCountArithmetic.count_eq]
  decide +kernel

theorem at60 {n m:ℕ} (h:Branch n y m) (b:¬Squarefree (seed n)) : 17≤(far n y (10^60)).card:=by
  apply FermatSmoothParityCount.threshold (L:=200) (J:=13) (K:=10) (H:=2689) (C:=6) h b
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  rw [FermatSmoothCountArithmetic.count_eq]
  decide +kernel

theorem at100 {n m:ℕ} (h:Branch n y m) (b:¬Squarefree (seed n)) : 14≤(far n y (10^100)).card:=by
  apply FermatSmoothParityCount.threshold (L:=333) (J:=21) (K:=17) (H:=11344) (C:=5) h b
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  rw [FermatSmoothCountArithmetic.count_eq]
  decide +kernel

theorem at300 {n m:ℕ} (h:Branch n y m) (b:¬Squarefree (seed n)) : 8≤(far n y (10^300)).card:=by
  apply FermatSmoothParityCount.threshold (L:=997) (J:=63) (K:=49) (H:=273066) (C:=5) h b
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  rw [FermatSmoothCountArithmetic.count_eq]
  decide +kernel

theorem at500 {n m:ℕ} (h:Branch n y m) (b:¬Squarefree (seed n)) : 5≤(far n y (10^500)).card:=by
  apply FermatSmoothParityCount.threshold (L:=1661) (J:=104) (K:=81) (H:=1234677) (C:=4) h b
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  rw [FermatSmoothCountArithmetic.count_eq]
  decide +kernel

theorem at900 {n m:ℕ} (h:Branch n y m) (b:¬Squarefree (seed n)) : 2≤(far n y (10^900)).card:=by
  apply FermatSmoothParityCount.threshold (L:=2990) (J:=187) (K:=146) (H:=7087352) (C:=3) h b
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  rw [FermatSmoothCountArithmetic.count_eq]
  decide +kernel

theorem at1100 {n m:ℕ} (h:Branch n y m) (b:¬Squarefree (seed n)) : 1≤(far n y (10^1100)).card:=by
  apply FermatSmoothParityCount.threshold (L:=3655) (J:=229) (K:=178) (H:=12914213) (C:=3) h b
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  rw [FermatSmoothCountArithmetic.count_eq]
  decide +kernel
end FermatDistantOrdinaryPrimes
#print axioms FermatDistantOrdinaryPrimes.at30
#print axioms FermatDistantOrdinaryPrimes.at60
#print axioms FermatDistantOrdinaryPrimes.at100
#print axioms FermatDistantOrdinaryPrimes.at300
#print axioms FermatDistantOrdinaryPrimes.at500
#print axioms FermatDistantOrdinaryPrimes.at900
#print axioms FermatDistantOrdinaryPrimes.at1100
