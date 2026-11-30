import FermatSmallFactorPhaseRule

/-! Explicit forbidden two-adic valuations for each repeated odd exponent. -/
namespace FermatFixedExcludedPhases
open FermatK4MultiplierWindow FermatFixed8039Phase FermatSmallFactorPhaseRule
set_option maxRecDepth 12000

def fixed : List (ℕ×ℕ) := [(15,3604481),(17,786433),(18,2967994369),(20,211812353),(21,84013918191617),(23,3238002689),(25,5871690055681),(28,12454868287489),(32,1288490188801),(34,172779387492499457),(36,4123168604161)]
private theorem fixed_cert : ∀r∈fixed,test 65537 r.1 r.2=true:=by decide +kernel

theorem fixed_off {n m:ℕ} (h:Branch n y m) : (n.factorization 65537).factorization 2 ∉ fixed.map Prod.fst:=by
  intro mem
  obtain ⟨r,rm,eq⟩:=List.mem_map.mp mem
  exact exclude h (by simp : 65537∈({65537,y}:Finset ℕ)) (fixed_cert r rm) eq.symm

def partner : List (ℕ×ℕ) := [(19,289783296294913),(20,3923771393),(21,754974721),(23,16726884353),(25,2483027969),(26,684510412801),(27,93894159106049),(29,91268055041),(32,130128919134209),(34,37508155554398209),(36,2748779069441),(37,17317308137473),(39,6597069766657),(50,493144159197069313)]
private theorem partner_cert : ∀r∈partner,test y r.1 r.2=true:=by decide +kernel

theorem partner_off {n m:ℕ} (h:Branch n y m) : (n.factorization y).factorization 2 ∉ partner.map Prod.fst:=by
  intro mem
  obtain ⟨r,rm,eq⟩:=List.mem_map.mp mem
  exact exclude h (by simp : y∈({65537,y}:Finset ℕ)) (partner_cert r rm) eq.symm
end FermatFixedExcludedPhases
#print axioms FermatFixedExcludedPhases.fixed_off
#print axioms FermatFixedExcludedPhases.partner_off
