import BinaryPartnerPeriodActual
import BinaryOrderWitnessPart00
import BinaryOrderWitnessPart01
import BinaryOrderWitnessPart02
import BinaryOrderWitnessPart03
import BinaryOrderWitnessPart04
import BinaryOrderWitnessPart05
import BinaryOrderWitnessPart06
import BinaryOrderWitnessPart07
import BinaryOrderWitnessPart08

namespace FermatRemainingPeriods
open FermatK4MultiplierWindow FermatBinaryPartition FermatGlobalPartnerPeriod
open FermatBinaryOrderCheck FermatBinaryOrderCuts FermatOrderWitnessPrimes

private theorem primeBlocks (i : ℕ) (hi : i < 26) : FermatBinaryOrderCheck.primeBlock i=true := by
  interval_cases i
  · exact FermatBinaryOrderEvidence.prime00
  · exact FermatBinaryOrderEvidence.prime01
  · exact FermatBinaryOrderEvidence.prime02
  · exact FermatBinaryOrderEvidence.prime03
  · exact FermatBinaryOrderEvidence.prime04
  · exact FermatBinaryOrderEvidence.prime05
  · exact FermatBinaryOrderEvidence.prime06
  · exact FermatBinaryOrderEvidence.prime07
  · exact FermatBinaryOrderEvidence.prime08
  · exact FermatBinaryOrderEvidence.prime09
  · exact FermatBinaryOrderEvidence.prime10
  · exact FermatBinaryOrderEvidence.prime11
  · exact FermatBinaryOrderEvidence.prime12
  · exact FermatBinaryOrderEvidence.prime13
  · exact FermatBinaryOrderEvidence.prime14
  · exact FermatBinaryOrderEvidence.prime15
  · exact FermatBinaryOrderEvidence.prime16
  · exact FermatBinaryOrderEvidence.prime17
  · exact FermatBinaryOrderEvidence.prime18
  · exact FermatBinaryOrderEvidence.prime19
  · exact FermatBinaryOrderEvidence.prime20
  · exact FermatBinaryOrderEvidence.prime21
  · exact FermatBinaryOrderEvidence.prime22
  · exact FermatBinaryOrderEvidence.prime23
  · exact FermatBinaryOrderEvidence.prime24
  · exact FermatBinaryOrderEvidence.prime25

private theorem cutBlocks (i : ℕ) (hi : i < 19) : FermatBinaryOrderCheck.cutBlock i=true := by
  interval_cases i
  · exact FermatBinaryOrderEvidence.cut00
  · exact FermatBinaryOrderEvidence.cut01
  · exact FermatBinaryOrderEvidence.cut02
  · exact FermatBinaryOrderEvidence.cut03
  · exact FermatBinaryOrderEvidence.cut04
  · exact FermatBinaryOrderEvidence.cut05
  · exact FermatBinaryOrderEvidence.cut06
  · exact FermatBinaryOrderEvidence.cut07
  · exact FermatBinaryOrderEvidence.cut08
  · exact FermatBinaryOrderEvidence.cut09
  · exact FermatBinaryOrderEvidence.cut10
  · exact FermatBinaryOrderEvidence.cut11
  · exact FermatBinaryOrderEvidence.cut12
  · exact FermatBinaryOrderEvidence.cut13
  · exact FermatBinaryOrderEvidence.cut14
  · exact FermatBinaryOrderEvidence.cut15
  · exact FermatBinaryOrderEvidence.cut16
  · exact FermatBinaryOrderEvidence.cut17
  · exact FermatBinaryOrderEvidence.cut18

private theorem coverBlocks (i : ℕ) (hi : i < 27) : FermatRemainingPeriods.coverBlock i=true := by
  interval_cases i
  · exact FermatBinaryOrderEvidence.cover00
  · exact FermatBinaryOrderEvidence.cover01
  · exact FermatBinaryOrderEvidence.cover02
  · exact FermatBinaryOrderEvidence.cover03
  · exact FermatBinaryOrderEvidence.cover04
  · exact FermatBinaryOrderEvidence.cover05
  · exact FermatBinaryOrderEvidence.cover06
  · exact FermatBinaryOrderEvidence.cover07
  · exact FermatBinaryOrderEvidence.cover08
  · exact FermatBinaryOrderEvidence.cover09
  · exact FermatBinaryOrderEvidence.cover10
  · exact FermatBinaryOrderEvidence.cover11
  · exact FermatBinaryOrderEvidence.cover12
  · exact FermatBinaryOrderEvidence.cover13
  · exact FermatBinaryOrderEvidence.cover14
  · exact FermatBinaryOrderEvidence.cover15
  · exact FermatBinaryOrderEvidence.cover16
  · exact FermatBinaryOrderEvidence.cover17
  · exact FermatBinaryOrderEvidence.cover18
  · exact FermatBinaryOrderEvidence.cover19
  · exact FermatBinaryOrderEvidence.cover20
  · exact FermatBinaryOrderEvidence.cover21
  · exact FermatBinaryOrderEvidence.cover22
  · exact FermatBinaryOrderEvidence.cover23
  · exact FermatBinaryOrderEvidence.cover24
  · exact FermatBinaryOrderEvidence.cover25
  · exact FermatBinaryOrderEvidence.cover26

private theorem certified {p : ℕ} (hp : eligible p=true) : p.Prime :=
  primes (transfer (count:=26) (by decide +kernel) primeBlocks) hp

theorem finite {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    ∃k : ℕ, (period y,k)∈survivors ∧ y=192*period y*k+1 ∧
      y*period y∣m ∧ y∣2^(16*period y)+1 := by
  obtain ⟨k,mem,shape,prod,power⟩:=FermatGlobalPartnerPeriod.finite h bad
  refine ⟨k,?_,shape,prod,power⟩
  have cov:covered (period y,k)=true :=
    transfer (count:=27) (by decide +kernel) coverBlocks _ mem
  rcases Bool.or_eq_true_iff.mp cov with first|last
  · rcases Bool.or_eq_true_iff.mp first with ex|hit
    · exact False.elim ((extra_excludes h (List.contains_iff_mem.mp ex))
        ((dvd_mul_left (period y) y).trans prod))
    · obtain ⟨row,hr,found⟩:=List.any_eq_true.mp hit
      have eq:key row=(period y,k):=beq_iff_eq.mp found
      have he:row.e=period y:=congrArg Prod.fst eq
      have hk:row.k=k:=congrArg Prod.snd eq
      have ok:check row=true:=transfer (count:=19) (by decide +kernel) cutBlocks _ hr
      exact False.elim (exclude h (fun _=>certified) ok (by simpa only [he,hk] using shape)
        (by simpa only [he] using prod))
  · exact List.contains_iff_mem.mp last

theorem exponent_lower {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    9832029136 ≤ n.factorization 2 := by
  obtain ⟨k,mem,shape,prod,_⟩:=finite h bad
  have low:9832029136 ≤ 16*(192*period y*k+1)*period y := (bounds _ mem).1
  rw [←shape,mul_assoc] at low
  exact h.exponent ▸ low.trans (Nat.mul_le_mul_left 16 (Nat.le_of_dvd h.odd.pos prod))

theorem squarefree {n y m : ℕ} (h : Branch n y m) (cap : n.factorization 2 < 9832029136) :
    Squarefree (seed n) := by
  by_contra bad
  exact (Nat.not_le_of_lt cap) (exponent_lower h bad)

theorem semiprime_upper {n y m p q : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n))
    (hm : m=p*q) (pp : p.Prime) (qp : q.Prime) : n.factorization 2 ≤ 23567872134736 := by
  obtain ⟨_,matchM,_⟩:=FermatGlobalPartnerPeriod.semiprime h bad hm pp qp
  obtain ⟨k,mem,shape,_,_⟩:=finite h bad
  have cap:16*(192*period y*k+1)*period y ≤ 23567872134736 := (bounds _ mem).2
  rw [←shape,mul_assoc,←matchM,←h.exponent] at cap
  exact cap

end FermatRemainingPeriods
