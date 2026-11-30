import BinarySource8039Suppliers
import BinaryModularPower

/-! A bounded odd factor certifies that a dyadic exponent phase of a
repeated prime cannot occur on the fixed branch. -/
namespace FermatSmallFactorPhaseRule
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatFixed8039Phase
open FermatActualExterior FermatOddSources FermatBand7933

def test (b k w:ℕ):Bool:=decide (1<w ∧ w≤1000000000000000000 ∧ ¬2∣w ∧ ¬65537∣w ∧ ¬y∣w ∧
  FermatK4RadixPower.divides w b (2^k)=true)

theorem exclude {n m b k w:ℕ} (h:Branch n y m) (bm:b∈({65537,y}:Finset ℕ)) (cert:test b k w=true) :
    (n.factorization b).factorization 2 ≠ k:=by
  obtain ⟨wp,small,odd,nz,ny,power⟩ : 1<w ∧ w≤1000000000000000000 ∧ ¬2∣w ∧ ¬65537∣w ∧ ¬y∣w ∧
    FermatK4RadixPower.divides w b (2^k)=true:=of_decide_eq_true cert
  intro phase
  let e:=n.factorization b
  let t:=ordCompl[2] e
  have rep:=(h.repeats b).mp bm
  have el:2≤e:=(rep.1.pow_dvd_iff_le_factorization h.perfect.2.ne').mp rep.2.2
  have bn:b∈n.primeFactors:=Nat.mem_primeFactors.mpr ⟨rep.1,(dvd_pow_self b (by decide : 2≠0)).trans rep.2.2,h.perfect.2.ne'⟩
  have form:2^k*t=e:=phase ▸ Nat.ordProj_mul_ordCompl_eq_self e 2
  have ot:Odd t:=Nat.not_even_iff_odd.mp (fun ev=>Nat.not_dvd_ordCompl Nat.prime_two (by omega : e≠0) ev.two_dvd)
  have dv:w∣shift n b:=by
    have part:=FermatK4RadixPower.divides_sound power
    change w∣1+b^e
    rw [←form,pow_mul,add_comm (1:ℕ)]
    exact (by simpa only [add_comm (1:ℕ)] using part : w∣b^(2^k)+1).trans
      (by simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow (b^(2^k)) 1)
  let r:=w.minFac
  have rp:r.Prime:=Nat.minFac_prime (by omega)
  have rd:r∣w:=Nat.minFac_dvd w
  have off {a:ℕ} (missing:¬a∣w) : r≠a:=fun eq=>missing (eq ▸ rd)
  have born:=member h.perfect bn rp (off odd) (rd.trans dv)
  have ro:r∈ordinary n {65537,y}:=mem_filter.mpr ⟨born,by simp [off nz,off ny]⟩
  have cut:=FermatSource8039.all_sources h ro ((Nat.le_of_dvd (by omega) rd).trans small)
  rcases mem_insert.mp bm with fixed|other
  · exact cut.2.2 (fixed ▸ rd.trans dv)
  · exact cut.2.1 ((mem_singleton.mp other) ▸ rd.trans dv)

end FermatSmallFactorPhaseRule
#print axioms FermatSmallFactorPhaseRule.exclude
