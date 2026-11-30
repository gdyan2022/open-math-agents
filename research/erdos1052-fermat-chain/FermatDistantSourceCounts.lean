import FermatDistantRepeatedLayers
import FermatSevenDivisorCount

/-! Distant primes supplied by the binary component and by the two
repeated odd components occupy disjoint places in the ordinary support. -/
namespace FermatDistantSourceCounts
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open FermatFixed8039Phase (y)
open FermatFixed8039Rows (Good)
open FermatFixed8039DivisorCount (oddPart)
open FermatSquarefreeRow7933 (half)
open FermatActualExterior FermatOddSources

theorem split {n m W:ℕ} (h:Branch n y m):
    ((roots n y).filter (fun p=>W<p)).card+
      ((half n y).primeFactors.filter (fun p=>W<p)).card+
      ((half n 65537).primeFactors.filter (fun p=>W<p)).card≤
        ((outside n y).filter (fun p=>W<p)).card:=by
  classical
  let B:=(roots n y).filter (fun p=>W<p)
  let Y:=(half n y).primeFactors.filter (fun p=>W<p)
  let Z:=(half n 65537).primeFactors.filter (fun p=>W<p)
  obtain ⟨gy,gz⟩:=FermatFixed8039Rows.rows h
  have zn:65537∈n.primeFactors:=by
    obtain ⟨zp,_,sq⟩:=(h.repeats 65537).mp (by simp)
    exact Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self 65537 (by decide : 2≠0)).trans sq,h.perfect.2.ne'⟩
  have apart {x M p t:ℕ} (g:Good n x M) (pm:p∈(half n x).primeFactors) (tn:t∈n.primeFactors) (neq:t≠x):¬p∣shift n t:=by
    intro dv
    have common:=Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors pm) dv
    rw [(g.2.2.2.2 t tn neq).gcd_eq_one] at common
    exact (Nat.prime_of_mem_primeFactors pm).not_dvd_one common
  have bs {p:ℕ} (pm:p∈B):p∣shift n 2:=by
    simpa only [seed,shift,add_comm (1:ℕ)] using (mem_filter.mp (mem_filter.mp pm).1).2
  have yz:Disjoint Y Z:=disjoint_left.mpr (by
    intro p ym zm
    apply apart gy (mem_filter.mp ym).1 zn (by decide)
    have eq:=gz.2.2.1
    rw [Nat.prod_primeFactors_of_squarefree gz.2.1] at eq
    rw [eq]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (mem_filter.mp zm).1) 2)
  have mixed:Disjoint B (Y∪Z):=disjoint_left.mpr (by
    intro p bm om
    rcases mem_union.mp om with ym|zm
    · exact apart gy (mem_filter.mp ym).1 (binary h) (by decide) (bs bm)
    · exact apart gz (mem_filter.mp zm).1 (binary h) (by decide) (bs bm))
  have sub:B∪(Y∪Z)⊆(outside n y).filter (fun p=>W<p):=by
    intro p mp
    rcases mem_union.mp mp with bm|other
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp bm).1).1,(mem_filter.mp bm).2⟩
    rcases mem_union.mp other with ym|zm
    · exact mem_filter.mpr ⟨(gy.2.2.2.1 p (mem_filter.mp ym).1).1,(mem_filter.mp ym).2⟩
    · exact mem_filter.mpr ⟨(gz.2.2.2.1 p (mem_filter.mp zm).1).1,(mem_filter.mp zm).2⟩
  have total:=card_le_card sub
  rw [card_union_of_disjoint mixed,card_union_of_disjoint yz] at total
  simpa only [B,Y,Z,Nat.add_assoc] using total

private theorem weaken (S:Finset ℕ) {u v:ℕ} (lo:u≤v):
    (S.filter (fun p=>v<p)).card≤(S.filter (fun p=>u<p)).card:=by
  apply card_le_card
  intro p pm
  exact mem_filter.mpr ⟨(mem_filter.mp pm).1,lo.trans_lt (mem_filter.mp pm).2⟩

theorem counts {n m t:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (shape:m=12408108071*t):
    (2*t.divisors.card+(oddPart (n.factorization y)).divisors.card+(oddPart (n.factorization 65537)).divisors.card
      ≤((outside n y).filter (fun p=>10^40<p)).card) ∧
    (2*t.divisors.card+(oddPart (n.factorization y)).divisors.card
      ≤((outside n y).filter (fun p=>10^75<p)).card):=by
  have binary:=(FermatSevenDivisorCount.all h bad shape).2
  have fixed:=FermatDistantRepeatedLayers.fixed h
  have partner:=FermatDistantRepeatedLayers.partner h
  have small40:=split (W:=10^40) h
  have small75:=split (W:=10^75) h
  have b40:=binary.trans (weaken _ (by decide +kernel : 10^40≤10^167))
  have b75:=binary.trans (weaken _ (by decide +kernel : 10^75≤10^167))
  have y40:=partner.trans (weaken _ (by decide +kernel : 10^40≤10^75))
  exact ⟨(Nat.add_le_add (Nat.add_le_add b40 y40) fixed).trans small40,
    (Nat.add_le_add b75 partner).trans ((Nat.le_add_right _ _).trans small75)⟩

end FermatDistantSourceCounts
#print axioms FermatDistantSourceCounts.split
#print axioms FermatDistantSourceCounts.counts
