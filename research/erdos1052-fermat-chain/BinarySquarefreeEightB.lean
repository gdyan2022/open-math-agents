import BinarySeedResidues
import LowMultiplierOrdinaryCounts

/-! The factors at 379, 457, 467 and 599 occur in the Brent tables
distributed with GAP FactInt (brfac2, slot 32*d). The factor at 1511
is listed in FactorDB entry 1000000000012174200. Each use here is
certified by exact arithmetic. The two needed prime factors carry
short Pocklington certificates. -/
namespace FermatEightBExclusions
open FermatK4MultiplierWindow

private theorem p7479491 : Nat.Prime 7479491 := by
  let accept (q:ℕ):=decide (q=43997)
  apply FermatK4Pocklington.node_sound (n:=7479491) (a:=2) (fs:=[(43997,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  obtain rfl : q=43997 := of_decide_eq_true ok
  norm_num1

private theorem p2496429711071 : Nat.Prime 2496429711071 := by
  let accept (q:ℕ):=decide (q=7479491)
  apply FermatK4Pocklington.node_sound (n:=2496429711071) (a:=2) (fs:=[(7479491,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  obtain rfl : q=7479491 := of_decide_eq_true ok
  exact p7479491

private theorem p467 : Nat.Prime 1119199368067350721 := by
  let accept (q:ℕ):=decide (q=2496429711071)
  apply FermatK4Pocklington.node_sound (n:=1119199368067350721) (a:=3) (fs:=[(2496429711071,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  obtain rfl : q=2496429711071 := of_decide_eq_true ok
  exact p2496429711071

private theorem p1511 : Nat.Prime 1384126672897 := by
  let accept (q:ℕ):=decide (q=2 ∨ q=1511)
  apply FermatK4Pocklington.node_sound (n:=1384126672897) (a:=5) (fs:=[(2,12),(1511,1)]) (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  rcases (show q=2 ∨ q=1511 from of_decide_eq_true ok) with rfl|rfl <;> norm_num1

def forbidden : List ℕ := [251,307,379,421,457,467,599,757,1511]

theorem excluded {n y m u:ℕ} (h:Branch n y m) (mem:u∈forbidden) : ¬u∣m := by
  simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact FermatK4CutoffPrimes.no251 h
  · exact FermatK4MultiplierPrimes.split_excluded h (by decide +kernel)
  · exact FermatK4MultiplierWindow.split (b:=272672549735297) h (by decide +kernel)
  · exact FermatK4CutoffPrimes.no421 h
  · exact FermatK4MultiplierWindow.split (b:=807006312894124481) h (by decide +kernel)
  · exact shifted (r:=23) h p467 (by decide) (by decide +kernel)
      (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  · exact FermatK4MultiplierWindow.split (b:=1332214337) h (by decide +kernel)
  · exact FermatK4MultiplierPrimes.split_excluded h (by decide +kernel)
  · exact shifted (r:=29) h p1511 (by decide) (by decide +kernel)
      (by norm_num1) (by decide) (by decide) (by decide) (by decide)

theorem no_partner751 {n m:ℕ} (h:Branch n 432577 m) : ¬432577∣m := by
  intro dm
  have w:=FermatK4RadixPower.divides_sound
    (by decide +kernel : FermatK4RadixPower.divides 27684929 2 (16*432577)=true)
  have lifted := FermatK4CutoffPrimes.layer h dm
  have cell : 27684929∣FermatOddSources.shift n 2 :=
    (by simpa only [add_comm (1:ℕ)] using w : 27684929∣2^(16*432577)+1).trans lifted
  have force:=FermatK4BinaryMultiplier.forced h.perfect h.repeats (by decide) h.known h.gap
    (FermatK4CutoffPrimes.binary h) cell (by decide) (by decide +kernel)
  exact (by decide +kernel : ¬432577∣27684929) force

end FermatEightBExclusions

/-! Finite arithmetic for a partner prime of the form 192*u*k+1.
Only 1,488 cells satisfy the two exponent bounds, the lower bound for
the partner and the coprimality test. The binary power is shared over
each row. The table does not require the putative partner to be prime. -/
namespace FermatEightBTable

def omitted : List ℕ := [251,307,379,421,457,467,599,757,1511]

private def cell (u v k : ℕ) : Bool :=
  let y:=192*u*k+1
  if 40423 ≤ y ∧ 1929379895 < 16*y*u ∧ 16*y*u ≤ 8000000000 ∧ v%y=0
  then decide (u=751 ∧ k=3) else true

private def row (u : ℕ) : Bool :=
  if 193 ≤ u ∧ u.Coprime (Nat.factorial 37) ∧ u∉omitted then
    (List.range (8000000000/(3072*u*u)+1)).all (cell u (2^(16*u)+1))
  else true

private def block (i : ℕ) : Bool := (List.range 32).all (fun j=>row (32*i+j))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block0 : block 0=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block1 : block 1=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block2 : block 2=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block3 : block 3=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block4 : block 4=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block5 : block 5=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block6 : block 6=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block7 : block 7=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block8 : block 8=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block9 : block 9=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block10 : block 10=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block11 : block 11=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block12 : block 12=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block13 : block 13=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block14 : block 14=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block15 : block 15=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block16 : block 16=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block17 : block 17=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block18 : block 18=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block19 : block 19=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block20 : block 20=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block21 : block 21=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block22 : block 22=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block23 : block 23=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block24 : block 24=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block25 : block 25=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block26 : block 26=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block27 : block 27=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block28 : block 28=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block29 : block 29=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block30 : block 30=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block31 : block 31=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block32 : block 32=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block33 : block 33=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block34 : block 34=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block35 : block 35=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block36 : block 36=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block37 : block 37=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block38 : block 38=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block39 : block 39=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block40 : block 40=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block41 : block 41=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block42 : block 42=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block43 : block 43=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block44 : block 44=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block45 : block 45=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block46 : block 46=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block47 : block 47=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block48 : block 48=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block49 : block 49=true := by decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
private theorem block50 : block 50=true := by decide +kernel

private theorem blocks (i : Fin 51) : block i.val=true := by
  fin_cases i
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50

theorem window {u y k : ℕ} (pr : u.Prime) (ul : 193 ≤ u) (kp : 0<k)
    (shape : y=192*u*k+1) (yl : 40423 ≤ y) (low : 1929379895<16*y*u)
    (high : 16*y*u ≤ 8000000000) (hit : y∣2^(16*u)+1) : u∈omitted ∨ u=751 ∧ y=432577 := by
  by_cases skip : u∈omitted
  · exact Or.inl skip
  right
  have base : 192*u ≤ 192*u*k := Nat.le_mul_of_pos_right _ kp
  have size : 3072*u*u ≤ 8000000000 := by
    have t:=Nat.mul_le_mul_right u (Nat.mul_le_mul_left 16 (show 192*u ≤ y by omega))
    nlinarith only [t,high]
  have ub : u<1614 := by
    by_contra! far
    have t:=Nat.mul_le_mul (Nat.mul_le_mul_left 3072 far) far
    omega
  have offWheel : ¬u∣Nat.factorial 37 := fun v=>by have:=pr.dvd_factorial.mp v; omega
  have wheel := pr.coprime_iff_not_dvd.mpr offWheel
  have rowok:=List.all_eq_true.mp (blocks ⟨u/32,by omega⟩) (u%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change row (32*(u/32)+u%32)=true at rowok
  rw [show 32*(u/32)+u%32=u by omega] at rowok
  unfold row at rowok
  rw [if_pos ⟨ul,wheel,skip⟩] at rowok
  have cap : k*(3072*u*u) ≤ 8000000000 := calc
    _ = 16*(192*u*k)*u := by ring
    _ ≤ 16*y*u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (by omega))
    _ ≤ _ := high
  have bound := (Nat.le_div_iff_mul_le (by positivity : 0<3072*u*u)).mpr cap
  have v:=List.all_eq_true.mp rowok k (List.mem_range.mpr (Nat.lt_succ_of_le bound))
  unfold cell at v
  dsimp only at v
  rw [←shape,if_pos ⟨yl,low,high,Nat.mod_eq_zero_of_dvd hit⟩] at v
  obtain ⟨eu,ek⟩:=of_decide_eq_true v
  exact ⟨eu,by rw [shape,eu,ek]⟩

end FermatEightBTable

/-! A nonsquarefree binary component puts the second repeated prime in
the progression 1 modulo 192. In the next exponent window its complementary
multiplier must be prime. The finite cases are certified separately. -/
namespace FermatEightBSquarefree
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition

theorem squarefree {n y m : ℕ} (h : Branch n y m) (cap : n.factorization 2 ≤ 8000000000) :
    Squarefree (seed n) := by
  by_contra bad
  by_cases low : n.factorization 2 ≤ 1929379895
  · exact bad (FermatExtendedSquarefreeWindow.squarefree h low)
  obtain ⟨u,mult,ne,_,div⟩:=FermatBinaryLiftActual.necessary h (fun _=>FermatBinaryLiftTable.window) bad
  have yp:=((h.repeats y).mp (by simp)).1
  have eq:=h.exponent
  have yl:=h.lower
  have um : u∣m := mult ▸ dvd_mul_left _ _
  have pos := Nat.pos_of_dvd_of_pos um h.odd.pos
  have total : n.factorization 2=16*y*u := by rw [eq,mult,mul_assoc]
  have ub : u ≤ 13000 := by
    have t:=Nat.mul_le_mul_right u (Nat.mul_le_mul_left 16 yl)
    omega
  have non1 : u≠1 := by
    intro hit
    have dv:y∣65537:=by simpa [hit] using div
    exact ne ((Nat.prime_dvd_prime_iff_eq yp (by norm_num1)).mp dv)
  have pr : u.Prime := by
    by_contra no
    have sq:=Nat.minFac_sq_le_self pos no
    have fl:=FermatK4First193.least_prime h (Nat.minFac_prime non1) ((Nat.minFac_dvd u).trans um)
    have ll:=Nat.pow_le_pow_left fl 2
    omega
  have ul:=FermatK4First193.least_prime h pr um
  have full : y∣seed n := by
    simpa only [seed,FermatOddSources.shift,add_comm (1:ℕ)] using div.trans (layer h um)
  have res:=FermatBinaryCongruences.other_residue h yp ne full (fun minor fresh=>FermatMinorityPartnerFree.off h fresh minor)
  obtain ⟨k,hk⟩:=FermatExceptionalIndex.support yp pr yl ne ul (by omega) div
  have shape : y=192*u*k+1 := by omega
  have positive : 0<k := by
    by_contra! tiny
    have zero:k=0:=by omega
    rw [zero,Nat.mul_zero] at shape
    omega
  rcases FermatEightBTable.window pr ul positive shape yl (by omega) (by omega) div with skip|⟨_,partner⟩
  · exact FermatEightBExclusions.excluded h skip um
  · have factor : y∣m := mult ▸ dvd_mul_right _ _
    rw [partner] at h factor
    exact FermatEightBExclusions.no_partner751 h factor

theorem forty {n y m : ℕ} (h : Branch n y m) (ne : y≠65537) (y4 : 4∣n.factorization y)
    (a48 : 48 ≤ n.factorization 2) (bad : ¬Squarefree (seed n)) :
    40 ≤ (EarlierPairArithmetic.FermatActualExterior.ordinary n {65537,y}).card :=
  FermatRamifiedRank.ramified_count (J:=38) (b:=115) (u:=34) (threshold:=8000000000) h ne y4 a48
    (fun _=>FermatBinaryLiftTable.window) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (squarefree h) bad

end FermatEightBSquarefree
