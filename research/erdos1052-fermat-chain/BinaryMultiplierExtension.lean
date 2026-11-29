import BinaryMultiplierPrimes

/-! The Brent table in GAP's FactInt package (tables/brent/brfac2, slot
3232) lists the factor 30645265308470943990680499073 of 2^1616+1.
The corresponding FactorDB entries have IDs 1000000000012151640 and
1100000000017309798.
Divisibility and primality are verified below. The primality tests use
the partial-order verifier of @CataP97 (9e4661effc). The obstruction uses
the earlier shifted-source lemma: this large prime would occur only once,
forcing its successor 11 into the forbidden gap below the ordinary core. -/
namespace FermatK4No101
open FermatK4MultiplierWindow

private theorem prime_4019 : Nat.Prime 4019 := by
  let accept (q : ℕ) := decide (q ∈ ([41,7] : List ℕ))
  apply FermatK4Pocklington.node_sound (n:=4019) (a:=2) (fs:=[(41,1),(7,2)])
    (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q ∈ ([41,7] : List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · norm_num1
  · norm_num1

private theorem prime_78031 : Nat.Prime 78031 := by
  let accept (q : ℕ) := decide (q ∈ ([17] : List ℕ))
  apply FermatK4Pocklington.node_sound (n:=78031) (a:=7) (fs:=[(17,2)])
    (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q ∈ ([17] : List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst q
  norm_num1

private theorem prime_127201351 : Nat.Prime 127201351 := by
  let accept (q : ℕ) := decide (q ∈ ([4019,211] : List ℕ))
  apply FermatK4Pocklington.node_sound (n:=127201351) (a:=6) (fs:=[(4019,1),(211,1)])
    (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q ∈ ([4019,211] : List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact prime_4019
  · norm_num1

private theorem prime_422303773 : Nat.Prime 422303773 := by
  let accept (q : ℕ) := decide (q ∈ ([78031] : List ℕ))
  apply FermatK4Pocklington.node_sound (n:=422303773) (a:=5) (fs:=[(78031,1)])
    (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q ∈ ([78031] : List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst q
  exact prime_78031

private theorem prime_30645265308470943990680499073 : Nat.Prime 30645265308470943990680499073 := by
  let accept (q : ℕ) := decide (q ∈ ([422303773,127201351] : List ℕ))
  apply FermatK4Pocklington.node_sound (n:=30645265308470943990680499073) (a:=5) (fs:=[(422303773,1),(127201351,1)])
    (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q ∈ ([422303773,127201351] : List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact prime_422303773
  · exact prime_127201351

theorem excluded {n y m : ℕ} (h : Branch n y m) : ¬101∣m :=
  shifted (r:=11) h prime_30645265308470943990680499073 (by decide)
    (by decide +kernel) (by norm_num1) (by decide) (by decide) (by decide) (by decide)

theorem least_prime {n y m p : ℕ} (h : Branch n y m) (pp : p.Prime) (dv : p∣m) : 103 ≤ p := by
  have lo := FermatK4MultiplierPrimes.least_prime h pp dv
  have a : p≠101 := fun eq=>excluded h (eq ▸ dv)
  have b : p≠102 := fun eq=>(by decide : ¬ Nat.Prime 102) (eq ▸ pp)
  omega

theorem lower_exponent {n y m : ℕ} (h : Branch n y m) (previous : 48 ≤ n.factorization 2) :
    1648 ≤ n.factorization 2 := by
  have eq := h.exponent
  have pr := Nat.minFac_prime (by omega : m≠1)
  have high := least_prime h pr (Nat.minFac_dvd m)
  have low := Nat.minFac_le (by omega : 0 < m)
  omega

end FermatK4No101

/- Further obstructions for the odd multiplier in the index-four branch.
A large binary factor can neither supply a missing small prime nor share
a simple core recipient with its already prescribed ordinary supplier. -/
namespace FermatK4MultiplierExtra
open Finset FermatBand7933 FermatActualExterior FermatOddSources FermatK4MultiplierWindow

theorem occupied {n y m d b r v : ℕ} (h : Branch n y m) (bp : b.Prime)
    (large : 17000000 ≤ b) (root : b∣2^(16*d)+1)
    (mr : r∈core) (mv : v∈core) (fresh : b≠v) (br : r∣b+1) (vr : r∣v+1) : ¬d∣m := by
  intro dm
  have low := h.lower
  have high := h.upper
  have lower (s : ℕ) (hs : s∈({65537,y}:Finset ℕ)) : 25000 ≤ s := by
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with e|e <;> omega
  have base := (FermatTwoEven7933.ordinary_data h.perfect h.repeats lower h.known h.gap).1
  have one (s : ℕ) (sm : s∈ordinary n {65537,y}) : n.factorization s=1 := by
    obtain ⟨sp,s2⟩ := prime sm
    have pos := sp.factorization_pos_of_dvd h.perfect.2.ne'
      (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp sm).1))
    have no : ¬2 ≤ n.factorization s := fun ge=>(mem_filter.mp sm).2
      ((h.repeats s).mpr ⟨sp,s2,(sp.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr ge⟩)
    omega
  have eq := h.exponent
  have odd := Nat.odd_iff.mp h.odd
  have bin : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,(Nat.prime_two.dvd_iff_one_le_factorization h.perfect.2.ne').mpr (by omega),h.perfect.2.ne'⟩
  obtain ⟨k,ek⟩ := dm
  have ko : Odd k := Nat.not_even_iff_odd.mp (fun e=>h.odd.not_two_dvd_nat (ek ▸ e.two_dvd.mul_left d))
  have div : 2^(16*d)+1∣shift n 2 := by
    simpa only [shift,eq,ek,one_pow,←pow_mul,Nat.mul_assoc,add_comm (1:ℕ)] using
      ko.nat_add_dvd_pow_add_pow ((2:ℕ)^(16*d)) 1
  have bm := member h.perfect bin bp (by omega) (root.trans div)
  have bOrd : b∈ordinary n {65537,y} := mem_filter.mpr
    ⟨bm,by simp only [mem_insert,mem_singleton]; omega⟩
  have sv (s : ℕ) (sm : s∈ordinary n {65537,y}) : shift n s=s+1 := by
    simp only [shift,one s sm,pow_one,add_comm]
  obtain ⟨rp,r2⟩ := prime (base mr)
  exact fresh (unique h.perfect rp r2 (one _ (base mr)) (mem_of_mem_erase bm)
    (mem_of_mem_erase (mem_filter.mp (base mv)).1)
    (by simpa only [sv _ bOrd] using br) (by simpa only [sv _ (base mv)] using vr))

private theorem prime_10625989057 : Nat.Prime 10625989057 := by
  let accept (q:ℕ) := decide (q=156781)
  apply FermatK4Pocklington.node_sound (n:=10625989057) (a:=3) (fs:=[(156781,1)])
    (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have eq : q=156781 := of_decide_eq_true ok
  subst q
  norm_num1

theorem no353 {n y m : ℕ} (h : Branch n y m) : ¬353∣m :=
  shifted (r:=3217) h prime_10625989057 (by decide) (by decide +kernel)
    (by norm_num1) (by decide) (by decide) (by decide) (by decide)

end FermatK4MultiplierExtra

/- At index four, all prime divisors of the odd binary multiplier are
at least 193. Eleven of the new exclusions use coprime divisors that
are both two modulo three. For 151 the ordinary binary factor supplies
the missing small prime 7621. For 181 it supplies the ordinary prime
7, whose unique source is already 223. Richard Brent's factor tables,
as distributed with GAP FactInt (tables/brent/brfac2, one-based entry
BRENTFACTORS[2][32*d]), supplied every listed binary factor. The
Pocklington certificates verify the needed primality independently
using @CataP97's partial-order criterion. -/
namespace FermatK4First193
open FermatK4MultiplierWindow FermatK4MultiplierExtra

def rows : List (ℕ × ℕ) := [
  (103,352387245377),
  (107,7992861655849793),
  (113,3610917787762433),
  (127,121716842346881),
  (137,356806860329139713),
  (139,45596510273),
  (149,699876294950849),
  (157,118727451572092606778897303489),
  (163,112674913585614055514615505166844218049),
  (167,47836534662980871617),
  (173,5379619073)]

private theorem valid_rows : rows.all (fun x=>valid x.1 x.2)=true := by decide +kernel

theorem by_split {n y m d : ℕ} (h : Branch n y m) (mem : d∈rows.map Prod.fst) : ¬d∣m := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  exact split h (List.all_eq_true.mp valid_rows r hr)

private theorem prime_3251 : Nat.Prime 3251 := by
  let accept (q : ℕ) := decide (q ∈ ([5] : List ℕ))
  apply FermatK4Pocklington.node_sound (n:=3251) (a:=3) (fs:=[(5,3)])
    (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q ∈ ([5] : List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst q
  norm_num1

private theorem prime_357611 : Nat.Prime 357611 := by
  let accept (q : ℕ) := decide (q ∈ ([3251] : List ℕ))
  apply FermatK4Pocklington.node_sound (n:=357611) (a:=2) (fs:=[(3251,1)])
    (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q ∈ ([3251] : List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst q
  exact prime_3251

private theorem prime_3815371785217 : Nat.Prime 3815371785217 := by
  let accept (q : ℕ) := decide (q ∈ ([357611,2] : List ℕ))
  apply FermatK4Pocklington.node_sound (n:=3815371785217) (a:=5) (fs:=[(357611,1),(2,10)])
    (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q ∈ ([357611,2] : List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact prime_357611
  · norm_num1

private theorem prime_211290113 : Nat.Prime 211290113 := by
  let accept (q : ℕ) := decide (q ∈ ([2,113] : List ℕ))
  apply FermatK4Pocklington.node_sound (n:=211290113) (a:=3) (fs:=[(2,11),(113,1)])
    (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q ∈ ([2,113] : List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · norm_num1
  · norm_num1

private theorem prime_30425776273 : Nat.Prime 30425776273 := by
  let accept (q : ℕ) := decide (q ∈ ([211290113] : List ℕ))
  apply FermatK4Pocklington.node_sound (n:=30425776273) (a:=2) (fs:=[(211290113,1)])
    (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q ∈ ([211290113] : List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst q
  exact prime_211290113

private theorem prime_1051 : Nat.Prime 1051 := by
  let accept (q : ℕ) := decide (q ∈ ([5,7] : List ℕ))
  apply FermatK4Pocklington.node_sound (n:=1051) (a:=2) (fs:=[(5,2),(7,1)])
    (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q ∈ ([5,7] : List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · norm_num1
  · norm_num1

private theorem prime_6123127 : Nat.Prime 6123127 := by
  let accept (q : ℕ) := decide (q ∈ ([1051,971] : List ℕ))
  apply FermatK4Pocklington.node_sound (n:=6123127) (a:=2) (fs:=[(1051,1),(971,1)])
    (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q ∈ ([1051,971] : List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact prime_1051
  · norm_num1

private theorem prime_176943400788230096583519361 : Nat.Prime 176943400788230096583519361 := by
  let accept (q : ℕ) := decide (q ∈ ([30425776273,6123127] : List ℕ))
  apply FermatK4Pocklington.node_sound (n:=176943400788230096583519361) (a:=3) (fs:=[(30425776273,1),(6123127,1)])
    (accept:=accept) ?_ (by decide +kernel)
  intro q _ ok
  have mem := of_decide_eq_true ok
  change q ∈ ([30425776273,6123127] : List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact prime_30425776273
  · exact prime_6123127

theorem no151 {n y m : ℕ} (h : Branch n y m) : ¬151∣m :=
  shifted (r:=7621) h prime_3815371785217 (by decide) (by decide +kernel)
    (by norm_num1) (by decide) (by decide) (by decide) (by decide)

theorem no181 {n y m : ℕ} (h : Branch n y m) : ¬181∣m :=
  occupied (r:=7) (v:=223) h prime_176943400788230096583519361 (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem table : ∀p : Fin 193, p.val.Prime → 103 ≤ p.val →
    p.val∈rows.map Prod.fst ∨ p.val∈FermatK4MultiplierPrimes.splits.map Prod.fst ∨
    p.val=151 ∨ p.val=181 := by decide +kernel

theorem least_prime {n y m p : ℕ} (h : Branch n y m) (pp : p.Prime) (dv : p∣m) : 193 ≤ p := by
  have lo := FermatK4No101.least_prime h pp dv
  by_contra! lt
  rcases table ⟨p,lt⟩ pp lo with a|b|c|e
  · exact by_split h a dv
  · exact FermatK4MultiplierPrimes.split_excluded h b dv
  · exact no151 h (c ▸ dv)
  · exact no181 h (e ▸ dv)

theorem lower_exponent {n y m : ℕ} (h : Branch n y m) (previous : 48 ≤ n.factorization 2) :
    3088 ≤ n.factorization 2 := by
  have eq := h.exponent
  have pr := Nat.minFac_prime (by omega : m≠1)
  have high := least_prime h pr (Nat.minFac_dvd m)
  have low := Nat.minFac_le (by omega : 0 < m)
  omega

end FermatK4First193

/- The multiplier 251 would force 144577 to be the second repeated
prime. The other binary factor 722881 then supplies the simple 361441,
which in turn supplies the excluded small prime 127. A two-block
certificate excludes 421. -/
namespace FermatK4CutoffPrimes
open Finset FermatOddSources FermatK4MultiplierWindow FermatBand7933

theorem binary {n y m : ℕ} (h : Branch n y m) : 2∈n.primeFactors := by
  have eq := h.exponent
  have odd := Nat.odd_iff.mp h.odd
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization h.perfect.2.ne').mpr (by omega),h.perfect.2.ne'⟩

theorem layer {n y m d : ℕ} (h : Branch n y m) (dm : d∣m) : 2^(16*d)+1∣shift n 2 := by
  obtain ⟨k,ek⟩ := dm
  have ko : Odd k := Nat.not_even_iff_odd.mp (fun e=>h.odd.not_two_dvd_nat (ek ▸ e.two_dvd.mul_left d))
  simpa only [shift,h.exponent,ek,one_pow,←pow_mul,Nat.mul_assoc,add_comm (1:ℕ)] using
    ko.nat_add_dvd_pow_add_pow ((2:ℕ)^(16*d)) 1

theorem entry {n y m d q : ℕ} (h : Branch n y m) (dm : d∣m) (qp : q.Prime) (q2 : q≠2)
    (root : q∣2^(16*d)+1) : q∈n.primeFactors :=
  mem_of_mem_erase (member h.perfect (binary h) qp q2 (root.trans (layer h dm)))

theorem simple {n y m p : ℕ} (h : Branch n y m) (pm : p∈n.primeFactors)
    (p2 : p≠2) (py : p≠y) (pz : p≠65537) : n.factorization p=1 := by
  have pp := Nat.prime_of_mem_primeFactors pm
  have pos := pp.factorization_pos_of_dvd h.perfect.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  have no : ¬2 ≤ n.factorization p := by
    intro ge
    have hit := (h.repeats p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr ge⟩
    simpa only [mem_insert,mem_singleton,pz,py,or_self] using hit
  omega

theorem step {n y m p s : ℕ} (h : Branch n y m) (pm : p∈n.primeFactors)
    (p2 : p≠2) (py : p≠y) (pz : p≠65537)
    (sp : s.Prime) (s2 : s≠2) (edge : s∣p+1) : s∈n.primeFactors :=
  mem_of_mem_erase (member h.perfect pm sp s2 (by
    simpa only [shift,simple h pm p2 py pz,pow_one,add_comm (1:ℕ)] using edge))

theorem absent {n y m s : ℕ} (h : Branch n y m) (s2 : s≠2)
    (sl : s<40423) (miss : s∉core) : s∉n.primeFactors := by
  intro sm
  have yl := h.lower
  have one := simple h sm s2 (by omega) (by omega)
  have sp := Nat.prime_of_mem_primeFactors sm
  exact miss (h.gap s sp s2 (Nat.dvd_of_mem_primeFactors sm)
    (fun sq=>by have := (sp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp sq; omega) (by omega))

theorem no251 {n y m : ℕ} (h : Branch n y m) : ¬251∣m := by
  intro div
  have b := entry h div (by norm_num1 : Nat.Prime 144577) (by decide) (by decide +kernel)
  have yid : 144577=y := by
    by_contra ne
    exact absent h (by decide : (23:ℕ)≠2) (by decide) (by decide)
      (step h b (by decide) ne (by decide) (by norm_num1) (by decide) (by decide))
  have c := entry h div (by norm_num1 : Nat.Prime 722881) (by decide) (by decide +kernel)
  have d := step h c (by decide) (by omega) (by decide) (by norm_num1 : Nat.Prime 361441)
    (by decide) (by decide)
  exact absent h (by decide : (127:ℕ)≠2) (by decide) (by decide)
    (step h d (by decide) (by omega) (by decide) (by norm_num1) (by decide) (by decide))

theorem no421 {n y m : ℕ} (h : Branch n y m) : ¬421∣m :=
  split (b:=2258337540110657) h (by decide +kernel)

end FermatK4CutoffPrimes
