import BinarySource8039NoBinary
import BinarySource8039SupplierRules

/-! Every ordinary prime of the fixed branch below the source cutoff has
an ordinary supplier. The increasing path exits the cutoff in finite time. -/
namespace FermatSource8039
open FermatK4MultiplierWindow FermatBinaryPartition FermatFixed8039Phase
open FermatActualExterior FermatOddSources
open FermatSource8039Rules (edge)
private theorem cover : FermatSource8039Rules.Covered := fun h p mem cap=>FermatSource8039Window.complete h p mem cap
private theorem noBin : FermatSource8039Rules.BinaryOff := fun h mem cap=>FermatSource8039Binary.no_binary h mem cap

theorem all_sources {n m p : ℕ} (h : Branch n y m) (ord : p∈ordinary n {65537,y}) (cap : p≤1000000000000000000) :
    (¬p∣seed n) ∧ (¬p∣shift n y) ∧ (¬p∣shift n 65537) := FermatSource8039Rules.all_sources cover noBin h ord cap

theorem supplier {n m p : ℕ} (h : Branch n y m) (mem : p∈outside n y) (cap : p≤1000000000000000000) :
    ∃!q : ℕ,q∈ordinary n {65537,y} ∧ p∣q+1 := FermatSource8039Rules.supplier cover noBin h mem cap

theorem chain {n m q : ℕ} (h : Branch n y m) (mem : q∈outside n y) (cap : q≤1000000000000000000) :
    ∃r : ℕ,1000000000000000000<r ∧ Relation.TransGen (edge n) q r :=
  FermatSource8039Rules.chain cover noBin h mem cap
end FermatSource8039
