import FermatSmallFactorPhaseRule
import BinaryLastPeriod

/-! An odd divisor of a chosen signed binary layer can rule out an
extra factor of the multiplier. No factorization of the large layer is used. -/
namespace FermatExtraIndexRule
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition FermatFixed8039Phase
open FermatActualExterior FermatOddSources FermatBand7933

def valid (d w:ℕ):Bool:=decide (1<w ∧ ¬2∣w ∧ ¬65537∣w ∧ ¬y∣w ∧
    FermatK4RadixPower.divides w 65536 d=true ∧
    (w≤1000000000000000000 ∨ (w%3=2 ∧ w.Coprime (2*5*65537*y))))

theorem denied {n m d w:ℕ} (h:Branch n y m) (test:valid d w=true):¬d∣m:=by
  obtain ⟨large,odd,nz,ny,check,cond⟩:1<w ∧ ¬2∣w ∧ ¬65537∣w ∧ ¬y∣w ∧
    FermatK4RadixPower.divides w 65536 d=true ∧
    (w≤1000000000000000000 ∨ (w%3=2 ∧ w.Coprime (2*5*65537*y))):=of_decide_eq_true test
  intro dm
  have edge:w∣shift n 2:=(by simpa only [Nat.add_comm (1:ℕ),pow_mul,show (2:ℕ)^16=65536 by decide]
    using FermatK4RadixPower.divides_sound check : w∣2^(16*d)+1).trans (layer h dm)
  rcases cond with small|⟨res,cop⟩
  · let r:=w.minFac
    have pr:r.Prime:=Nat.minFac_prime (by omega)
    have rd:r∣w:=Nat.minFac_dvd w
    have off {t:ℕ} (miss:¬t∣w):r≠t:=fun eq=>miss (eq ▸ rd)
    have rm:=member h.perfect (binary h) pr (off odd) (rd.trans edge)
    have ord:r∈ordinary n {65537,y}:=mem_filter.mpr ⟨rm,by simp [off nz,off ny]⟩
    have no:=(FermatSource8039.all_sources h ord ((Nat.le_of_dvd (by omega) rd).trans small)).1
    exact no (by simpa only [seed,shift,add_comm (1:ℕ)] using rd.trans edge)
  · have twice:w∣2*n:=edge.trans ((total h.perfect) ▸ dvd_prod_of_mem (shift n) (binary h))
    exact FermatFixed8039Phase.minor h res cop ((Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp (fun ev=>odd ev.two_dvd))).dvd_of_dvd_mul_left twice)

abbrev base:ℕ:=12408108071
def good (p:ℕ) (d w:ℕ):Bool:=decide (d∣p*base ∧ valid d w=true)
theorem extra {n m t p d w:ℕ} (h:Branch n y m) (shape:m=base*t)
    (cert:good p d w=true) : ¬p∣t:=by
  obtain ⟨part,test⟩:d∣p*base ∧ valid d w=true:=of_decide_eq_true cert
  intro pt
  apply denied h test
  rw [shape,Nat.mul_comm base]
  obtain ⟨k,ht⟩:=pt
  apply part.trans
  exact ⟨k,by rw [ht]; ac_rfl⟩
end FermatExtraIndexRule
#print axioms FermatExtraIndexRule.denied
#print axioms FermatExtraIndexRule.extra
