import BinarySource8039Suppliers
import FermatCertifiedRoots8039
import FermatTenWindow14

/-! A lower bound on the number of ordinary primes outside the complete
source window of ten to the eighteenth. -/
namespace FermatCertifiedRoots18
open FermatFixed8039Phase (y)
open FermatK4MultiplierWindow FermatBinaryPartition FermatFixed8039DivisorCount

theorem count {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    9≤((outside n y).filter (fun p=>1000000000000000000<p)).card ∧
    m.divisors.card+(oddPart (n.factorization y)).divisors.card+
      (oddPart (n.factorization 65537)).divisors.card+3≤((outside n y).filter (fun p=>1000000000000000000<p)).card:=
  ⟨FermatFixed8039Nine.nine h bad (fun _=>FermatSource8039.all_sources h),
   FermatCertifiedRoots8039.budget h bad (fun _=>FermatSource8039.all_sources h)⟩
end FermatCertifiedRoots18
#print axioms FermatCertifiedRoots18.count

namespace FermatCertifiedRoots18
open FermatFixed8039Phase (y)
open FermatK4MultiplierWindow FermatBinaryPartition
theorem ten {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    10≤((outside n y).filter (fun p=>1000000000000000000<p)).card:=
  FermatTenWindow14.apply_window (K:=1077) (L:=60) FermatSource8039Window.w.pool h bad
    (fun _=>FermatSource8039.all_sources h) (FermatSource8039Window.complete h)
    (by decide +kernel) (by decide) (by decide)
end FermatCertifiedRoots18
#print axioms FermatCertifiedRoots18.ten
