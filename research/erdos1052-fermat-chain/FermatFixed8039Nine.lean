import FermatFixed8039MixedCount
import FermatFixed8039LayerBonus

namespace FermatFixed8039Nine
open Finset FermatK4MultiplierWindow FermatFixed8039Phase FermatFixed8039DivisorCount
open FermatBinaryPartition FermatActualExterior FermatOddSources

theorem nine {n m W:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (cut:∀p∈ordinary n {65537,y},p≤W →
      ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537) :
    9 ≤ ((outside n y).filter (fun p=>W<p)).card:=by
  have pos {q:ℕ} (mem:q∈({65537,y}:Finset ℕ)) :
      0 < (oddPart (n.factorization q)).divisors.card:=by
    obtain ⟨qp,_,sq⟩:=(h.repeats q).mp mem
    have e:2 ≤ n.factorization q:=(qp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp sq
    have v:0 < oddPart (n.factorization q):=Nat.ordCompl_pos 2 (by omega)
    exact card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,v.ne'⟩⟩
  have cy:=pos (q:=y) (by simp)
  have cz:=pos (q:=65537) (by simp)
  have b:=FermatFixed8039MixedCount.six_binary h bad
  have full:=FermatFixed8039LayerBonus.above h cut
  omega

end FermatFixed8039Nine
#print axioms FermatFixed8039Nine.nine
