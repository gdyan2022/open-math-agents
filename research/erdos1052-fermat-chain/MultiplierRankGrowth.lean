import LowMultiplierOrdinaryCounts
import Mathlib.Data.Nat.Size

/-! In the low branch the number of ordinary primes grows at least linearly
with the number of prime factors of the odd multiplier, with multiplicity.
All component estimates come from the parameterized binary rank theorem. -/
namespace FermatMultiplierRank
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatK4MultiplierWindow FermatK4CutoffPrimes

private theorem list_product (xs : List ℕ) (h : ∀p∈xs,193 ≤ p) : 193^xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ]
    rw [mul_comm (193^ps.length)]
    exact Nat.mul_le_mul (h p (.head _)) (ih (fun v hv=>h v (.tail _ hv)))

theorem multiplier {n y m : ℕ} (h : Branch n y m) : 193^m.primeFactorsList.length ≤ m := by
  exact (list_product m.primeFactorsList (fun _ hp=>FermatK4First193.least_prime h
    (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))).trans_eq
    (Nat.prod_primeFactorsList h.odd.pos.ne')

theorem budget {n y m J : ℕ} (h : Branch n y m) (ne : y≠65537)
    (ey : Even (n.factorization y)) (ez : Even (n.factorization 65537)) (a48 : 48 ≤ n.factorization 2)
    (test : FermatRamifiedRank.WindowTest) (few : (ordinary n {65537,y}).card ≤ J) (lo : 39 ≤ J) :
    n.factorization 2 ≤ (J+111)*2^(J-12) := by
  have basecap : 2*(J-10)*(34360432957*177481*2500000*26100000000) ≤ 2^(J+110) := by
    rw [pow_add]
    calc _ = (J-10)*(2*(34360432957*177481*2500000*26100000000)) := by ring
         _ ≤ _ := Nat.mul_le_mul ((Nat.sub_le J 10).trans J.lt_two_pow_self.le) (by decide +kernel)
  have logcap : (J+110)*2^(J-10-1) ≤ 2^(2*J+128) := by
    calc _ ≤ 2^(J+110)*2^(J-10-1) := Nat.mul_le_mul_right _ (J+110).lt_two_pow_self.le
         _ = 2^(J+110+(J-10-1)) := (pow_add _ _ _).symm
         _ ≤ _ := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have initial := FermatRamifiedRank.window h ne ey ez a48 test few basecap logcap
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le lo
  have room : 2*J+128+(J+28)+74 ≤ 2^(J-12) := by
    rw [show J-12=27+i by omega,pow_add]
    have v : i+1 ≤ 2^i := i.lt_two_pow_self
    have seed := Nat.mul_le_mul_left 134217728 v
    omega
  apply initial.trans
  calc _ ≤ 2^(J-12)+(J+110)*2^(J-12) := Nat.add_le_add room
          (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
       _ = _ := by ring

theorem quantity {n y m : ℕ} (h : Branch n y m) (ne : y≠65537)
    (ey : Even (n.factorization y)) (ez : Even (n.factorization 65537)) (a48 : 48 ≤ n.factorization 2)
    (test : FermatRamifiedRank.WindowTest) (rank : 39 ≤ (ordinary n {65537,y}).card) :
    let j:=(ordinary n {65537,y}).card
    16*193^m.primeFactorsList.length ≤ (j+111)*2^(j-12) := by
  have b:=budget h ne ey ez a48 test (le_refl _) rank
  rw [h.exponent] at b
  exact (Nat.mul_le_mul_left 16 (multiplier h)).trans b

private theorem growth (i : ℕ) : (7*(4+i)+122)*2^(7*(4+i)-1) < 16*193^(4+i) := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    let k:=4+i
    change (7*(k+1)+122)*2^(7*(k+1)-1) < 16*193^(k+1)
    change (7*k+122)*2^(7*k-1) < 16*193^k at ih
    have kp : 4 ≤ k := by dsimp only [k]; omega
    have coef : (7*(k+1)+122)*128 ≤ (7*k+122)*193 := by omega
    rw [show 7*(k+1)-1=(7*k-1)+7 by omega,pow_add,pow_succ 193]
    calc _ = ((7*(k+1)+122)*128)*2^(7*k-1) := by ring
         _ ≤ ((7*k+122)*193)*2^(7*k-1) := Nat.mul_le_mul_right _ coef
         _ = ((7*k+122)*2^(7*k-1))*193 := by ring
         _ < (16*193^k)*193 := Nat.mul_lt_mul_of_pos_right ih (by decide)
         _ = _ := by ring

theorem linear {n y m k : ℕ} (h : Branch n y m) (ne : y≠65537) (y4 : 4∣n.factorization y)
    (a48 : 48 ≤ n.factorization 2) (test : FermatRamifiedRank.WindowTest)
    (large : 4 ≤ k) (count : k ≤ m.primeFactorsList.length) :
    7*k+12 ≤ (ordinary n {65537,y}).card := by
  have order : ({65537,y}:Finset ℕ)={y,65537} := pair_comm _ _
  have spec : ∀p : ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by simpa only [←order] using h.repeats
  have zd := FermatLowDirectPhase.divisible h.perfect spec h.lower h.upper (order ▸ FermatBinaryPartition.base h)
  have ey := even_iff_two_dvd.mpr ((by decide : 2∣4).trans y4)
  have ez := even_iff_two_dvd.mpr ((by decide : 2∣128).trans zd)
  by_contra! small
  have b:=budget (J:=7*k+11) h ne ey ez a48 test (by omega) (by omega)
  obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le large
  have strict := growth i
  rw [←eq] at strict
  rw [show 7*k+11+111=7*k+122 by omega,show 7*k+11-12=7*k-1 by omega] at b
  have mmin := (Nat.pow_le_pow_right (by decide : 0<193) count).trans (multiplier h)
  exact (not_lt_of_ge (by simpa only [h.exponent] using Nat.mul_le_mul_left 16 mmin)) (b.trans_lt strict)

end FermatMultiplierRank

/-! Quantitative form of the rank estimate. The only growing factor besides
2^j on the right is the bit length of the number of prime factors of m. -/
namespace FermatMultiplierRankSharp
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatK4MultiplierWindow

private theorem room {j : ℕ} (lower : 39 ≤ j) : 2*j+91 ≤ 2^(j-12) := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le lower
  rw [show j-12=27+i by omega,pow_add]
  have v : i+1 ≤ 2^i := i.lt_two_pow_self
  have seed := Nat.mul_le_mul_left 134217728 v
  omega

theorem separation {n y m k : ℕ} (h : Branch n y m) (ne : y≠65537)
    (y4 : 4∣n.factorization y) (a48 : 48 ≤ n.factorization 2) (test : FermatRamifiedRank.WindowTest)
    (kl : 4 ≤ k) (count : k ≤ m.primeFactorsList.length) :
    65536*193^k ≤ (114+k.size)*2^(ordinary n {65537,y}).card := by
  let j:=(ordinary n {65537,y}).card
  change 65536*193^k ≤ (114+k.size)*2^j
  by_cases wide : 8*k+12 ≤ j
  · have base : 193^k ≤ ((2:ℕ)^8)^k := Nat.pow_le_pow_left (by decide) _
    have price : 65536 ≤ (114+k.size)*2^12 := by omega
    calc _ ≤ ((114+k.size)*2^12)*((2^8)^k) := Nat.mul_le_mul price base
         _ = (114+k.size)*2^(8*k+12) := by rw [←pow_mul,pow_add]; ring
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) wide)
  have rank := FermatMultiplierRank.linear h ne y4 a48 test kl count
  change 7*k+12 ≤ j at rank
  have jl : 39 ≤ j := by omega
  let b:=113+k.size
  let C:=34360432957*177481*2500000*26100000000
  have cap : 2*(j-10)*C ≤ 2^b := by
    change 2*(j-10)*C ≤ 2^(113+k.size)
    rw [pow_add]
    calc _ ≤ (18*k)*C := Nat.mul_le_mul_right _ (by omega)
         _ = (18*C)*k := by ring
         _ ≤ _ := Nat.mul_le_mul (by decide +kernel : 18*C ≤ 2^113) (Nat.lt_size_self k).le
  have logcap : b*2^(j-10-1) ≤ 2^(b+(j-11)) := by
    rw [pow_add,show j-10-1=j-11 by omega]
    exact Nat.mul_le_mul_right _ b.lt_two_pow_self.le
  have order : ({65537,y}:Finset ℕ)={y,65537} := pair_comm _ _
  have spec : ∀p : ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by simpa only [←order] using h.repeats
  have zd:=FermatLowDirectPhase.divisible h.perfect spec h.lower h.upper (order ▸ FermatBinaryPartition.base h)
  have ey:=even_iff_two_dvd.mpr ((by decide : 2∣4).trans y4)
  have ez:=even_iff_two_dvd.mpr ((by decide : 2∣128).trans zd)
  have upper:=FermatRamifiedRank.window (J:=j) h ne ey ez a48 test (le_refl _) cap logcap
  let x:=2^(j-12)
  have xp : 0<x := pow_pos (by decide) _
  have restored : b*(x-1)+b=b*x := by rw [←Nat.mul_succ,show (x-1).succ=x by omega]
  have rem := room jl
  change 2*j+91 ≤ x at rem
  change n.factorization 2 ≤ b+(j-11)+(j+28)+74+b*(x-1) at upper
  have derived : n.factorization 2 ≤ (114+k.size)*x := by
    rw [show 114+k.size=b+1 by dsimp [b]; omega,Nat.add_mul,one_mul]
    omega
  have ml:193^k ≤ m := (Nat.pow_le_pow_right (by decide : 0<193) count).trans (FermatMultiplierRank.multiplier h)
  rw [h.exponent] at derived
  have h2:=Nat.mul_le_mul_right 4096 ((Nat.mul_le_mul_left 16 ml).trans derived)
  calc _ = (16*193^k)*4096 := by ring
       _ ≤ ((114+k.size)*x)*4096 := h2
       _ = (114+k.size)*2^j := by
         rw [mul_assoc,show (4096:ℕ)=2^12 by decide,show x=2^(j-12) from rfl,←pow_add]
         rw [show j-12+12=j by omega]

end FermatMultiplierRankSharp

namespace FermatAllMultiplierRanks
open Finset FermatK4MultiplierWindow EarlierPairArithmetic.FermatActualExterior

private theorem three {m:ℕ} (mp : 0 < m) (count : 3 ≤ m.primeFactorsList.length) :
    ∃p q r:ℕ,p.Prime ∧ q.Prime ∧ r.Prime ∧ p*q*r∣m := by
  cases h:m.primeFactorsList with
  | nil => simp [h] at count
  | cons p ps =>
    cases ps with
    | nil => simp [h] at count
    | cons q qs =>
      cases qs with
      | nil => simp [h] at count
      | cons r rs =>
        have mem (x:ℕ) (hx:x∈p::q::r::rs) : x.Prime := Nat.prime_of_mem_primeFactorsList (h.symm ▸ hx)
        refine ⟨p,q,r,mem p (by simp),mem q (by simp),mem r (by simp),?_⟩
        have total:=Nat.prod_primeFactorsList mp.ne'
        rw [h] at total
        simp only [List.prod_cons,←Nat.mul_assoc] at total
        exact total ▸ dvd_mul_right (p*q*r) rs.prod

theorem linear {n y m:ℕ} (h:Branch n y m) (ne:y≠65537) (y4:4∣n.factorization y) (a48:48≤n.factorization 2) :
    7*m.primeFactorsList.length+12≤(ordinary n {65537,y}).card := by
  let k:=m.primeFactorsList.length
  change 7*k+12≤_
  by_cases high:4≤k
  · exact FermatMultiplierRank.linear h ne y4 a48 (fun _=>FermatBinaryLiftTable.window) high le_rfl
  by_cases at3:3≤k
  · obtain ⟨p,q,r,pp,qp,rp,dvd⟩:=three h.odd.pos at3
    have v:=FermatLowMultiplierCounts.triple h ne y4 a48 pp qp rp dvd
    omega
  by_cases at2:2≤k
  · have np:¬m.Prime:=by
      intro pp
      dsimp only [k] at at2
      simp [Nat.primeFactorsList_prime pp] at at2
    have v:=FermatLowMultiplierCounts.composite h ne y4 a48 np
    omega
  have v : 20 ≤ (ordinary n {65537,y}).card := FermatLowTwentyComplete.twenty h ne y4 a48
  omega

end FermatAllMultiplierRanks
