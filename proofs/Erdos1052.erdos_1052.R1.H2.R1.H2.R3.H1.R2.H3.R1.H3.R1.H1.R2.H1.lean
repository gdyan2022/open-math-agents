import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1_H1_R2
import Mathlib

/-! Fermat-to-Fermat chains of ordinary primes exclude the four exponents
64, 128, 256 and 512. Every ordinary prime at least 59 is one modulo three.
All primality and factorization certificates are checked by the kernel. -/

/- Reverse traversal of an ascending chain of simple primes. A certificate
records only predecessors at or above the starting threshold. -/
namespace FermatReverse

inductive Avoid (z : ℕ) : ℕ → Prop
  | small {x} (h : x < 4*z-1) : Avoid z x
  | node {x} (h : ¬z ∣ x+1)
      (step : ∀ t : ℕ, t.Prime → t≠2 → t∣x+1 → 2*t≤x+1 → Avoid z t) : Avoid z x

def Edge (n u v : ℕ) : Prop :=
  v ∈ n.primeFactors.erase 2 ∧ n.factorization v=1 ∧ u∣v+1 ∧ 2*u≤v+1

theorem obstruct {n z p q : ℕ} (pm : p ∈ n.primeFactors.erase 2)
    (hd : z∣p+1) (hp : 4*z-1≤p) (path : Relation.ReflTransGen (Edge n) p q) :
    ¬ Avoid z q := by
  have advance : ∀ {u}, Relation.ReflTransGen (Edge n) p u →
      u ∈ n.primeFactors.erase 2 ∧ p≤u ∧ ¬Avoid z u := by
    intro u h
    induction h with
    | refl =>
      refine ⟨pm, le_rfl, ?_⟩
      intro av
      cases av with
      | small hs => omega
      | node no _ => exact no hd
    | @tail u v _ e ih =>
      obtain ⟨um, up, no⟩ := ih
      obtain ⟨vm, _, dv, sz⟩ := e
      have prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase um)
      have ge := prime.two_le
      refine ⟨vm, (by omega), ?_⟩
      intro av
      cases av with
      | small hs => omega
      | node _ st => exact no (st u prime (Finset.mem_erase.mp um).1 dv sz)
  exact (advance path).2.2
end FermatReverse

/- Kernel-checked Lucas certificates and reverse-chain obstructions for the
sixth through ninth Fermat numbers. The factorizations are classical: see
A. K. Lenstra, H. W. Lenstra Jr., M. S. Manasse and J. M. Pollard,
The factorization of the ninth Fermat number (1993), and Keller's tables.
Some Lucas certificate input data follow Denyven's FermatNineData. -/
namespace FermatWindow
open FermatReverse

set_option maxRecDepth 15000 in
private theorem prime_2 : Nat.Prime 2 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_3 : Nat.Prime 3 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_5 : Nat.Prime 5 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_7 : Nat.Prime 7 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_11 : Nat.Prime 11 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_13 : Nat.Prime 13 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_17 : Nat.Prime 17 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_19 : Nat.Prime 19 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_23 : Nat.Prime 23 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_29 : Nat.Prime 29 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_31 : Nat.Prime 31 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_37 : Nat.Prime 37 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_41 : Nat.Prime 41 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_43 : Nat.Prime 43 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_47 : Nat.Prime 47 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_59 : Nat.Prime 59 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_67 : Nat.Prime 67 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_71 : Nat.Prime 71 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_83 : Nat.Prime 83 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_101 : Nat.Prime 101 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_139 : Nat.Prime 139 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_157 : Nat.Prime 157 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_163 : Nat.Prime 163 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_173 : Nat.Prime 173 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_181 : Nat.Prime 181 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_191 : Nat.Prime 191 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_223 : Nat.Prime 223 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_239 : Nat.Prime 239 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_281 : Nat.Prime 281 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_283 : Nat.Prime 283 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_373 : Nat.Prime 373 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_431 : Nat.Prime 431 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_433 : Nat.Prime 433 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_439 : Nat.Prime 439 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_449 : Nat.Prime 449 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_487 : Nat.Prime 487 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_509 : Nat.Prime 509 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_719 : Nat.Prime 719 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_1129 : Nat.Prime 1129 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_1217 : Nat.Prime 1217 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_1279 : Nat.Prime 1279 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_1531 : Nat.Prime 1531 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_1543 : Nat.Prime 1543 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_1549 : Nat.Prime 1549 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_1699 : Nat.Prime 1699 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_1783 : Nat.Prime 1783 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_1789 : Nat.Prime 1789 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_2203 : Nat.Prime 2203 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_5741 : Nat.Prime 5741 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_6173 : Nat.Prime 6173 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_8861 : Nat.Prime 8861 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_10079 : Nat.Prime 10079 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_11299 : Nat.Prime 11299 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_12497 : Nat.Prime 12497 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_15661 : Nat.Prime 15661 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_16069 : Nat.Prime 16069 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_16747 : Nat.Prime 16747 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_16879 : Nat.Prime 16879 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_20939 : Nat.Prime 20939 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_26041 : Nat.Prime 26041 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_26813 : Nat.Prime 26813 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_68659 : Nat.Prime 68659 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_173897 : Nat.Prime 173897 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_212923 : Nat.Prime 212923 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_227489 : Nat.Prime 227489 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_274177 : Nat.Prime 274177 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_283139 : Nat.Prime 283139 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_594163 : Nat.Prime 594163 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_876769 : Nat.Prime 876769 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_933019 : Nat.Prime 933019 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_1604753 : Nat.Prime 1604753 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_1642657 : Nat.Prime 1642657 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_1677019 : Nat.Prime 1677019 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_1746751 : Nat.Prime 1746751 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_1827937 : Nat.Prime 1827937 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_1896229 : Nat.Prime 1896229 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_2424833 : Nat.Prime 2424833 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_2865899 : Nat.Prime 2865899 := by norm_num
set_option maxRecDepth 15000 in
private theorem prime_2998279 : Nat.Prime 2998279 := by norm_num

set_option maxRecDepth 15000 in
private theorem prime_6939437 : Nat.Prime 6939437 := by
  refine lucas_primality 6939437 (2 : ZMod 6939437) ?_ (fun p hp hd => ?_)
  · rw [show 6939437-1=6939436 by decide]
    reduce_mod_char
  · have decomp : 6939437-1=([2^2, 7^1, 139^1, 1783^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6939437-1)/2=3469718 by decide]
      have val : (2 : ZMod 6939437)^3469718=6939436 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6939437-1)/7=991348 by decide]
      have val : (2 : ZMod 6939437)^991348=4173844 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_139).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6939437-1)/139=49924 by decide]
      have val : (2 : ZMod 6939437)^49924=4771566 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1783).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6939437-1)/1783=3892 by decide]
      have val : (2 : ZMod 6939437)^3892=1814079 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_8094811 : Nat.Prime 8094811 := by
  refine lucas_primality 8094811 (3 : ZMod 8094811) ?_ (fun p hp hd => ?_)
  · rw [show 8094811-1=8094810 by decide]
    reduce_mod_char
  · have decomp : 8094811-1=([2^1, 3^1, 5^1, 47^1, 5741^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (8094811-1)/2=4047405 by decide]
      have val : (3 : ZMod 8094811)^4047405=8094810 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (8094811-1)/3=2698270 by decide]
      have val : (3 : ZMod 8094811)^2698270=6862708 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (8094811-1)/5=1618962 by decide]
      have val : (3 : ZMod 8094811)^1618962=2631452 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_47).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (8094811-1)/47=172230 by decide]
      have val : (3 : ZMod 8094811)^172230=510413 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5741).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (8094811-1)/5741=1410 by decide]
      have val : (3 : ZMod 8094811)^1410=1378480 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_9446329 : Nat.Prime 9446329 := by
  refine lucas_primality 9446329 (17 : ZMod 9446329) ?_ (fun p hp hd => ?_)
  · rw [show 9446329-1=9446328 by decide]
    reduce_mod_char
  · have decomp : 9446329-1=([2^3, 3^3, 101^1, 433^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (9446329-1)/2=4723164 by decide]
      have val : (17 : ZMod 9446329)^4723164=9446328 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (9446329-1)/3=3148776 by decide]
      have val : (17 : ZMod 9446329)^3148776=3621981 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_101).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (9446329-1)/101=93528 by decide]
      have val : (17 : ZMod 9446329)^93528=817334 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_433).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (9446329-1)/433=21816 by decide]
      have val : (17 : ZMod 9446329)^21816=6145260 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_10608557 : Nat.Prime 10608557 := by
  refine lucas_primality 10608557 (2 : ZMod 10608557) ?_ (fun p hp hd => ?_)
  · rw [show 10608557-1=10608556 by decide]
    reduce_mod_char
  · have decomp : 10608557-1=([2^2, 7^1, 223^1, 1699^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (10608557-1)/2=5304278 by decide]
      have val : (2 : ZMod 10608557)^5304278=10608556 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (10608557-1)/7=1515508 by decide]
      have val : (2 : ZMod 10608557)^1515508=1882900 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_223).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (10608557-1)/223=47572 by decide]
      have val : (2 : ZMod 10608557)^47572=5714002 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1699).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (10608557-1)/1699=6244 by decide]
      have val : (2 : ZMod 10608557)^6244=7016811 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_10948139 : Nat.Prime 10948139 := by
  refine lucas_primality 10948139 (2 : ZMod 10948139) ?_ (fun p hp hd => ?_)
  · rw [show 10948139-1=10948138 by decide]
    reduce_mod_char
  · have decomp : 10948139-1=([2^1, 23^1, 29^2, 283^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (10948139-1)/2=5474069 by decide]
      have val : (2 : ZMod 10948139)^5474069=10948138 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_23).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (10948139-1)/23=476006 by decide]
      have val : (2 : ZMod 10948139)^476006=2307381 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (10948139-1)/29=377522 by decide]
      have val : (2 : ZMod 10948139)^377522=7332951 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_283).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (10948139-1)/283=38686 by decide]
      have val : (2 : ZMod 10948139)^38686=1301661 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_11051587 : Nat.Prime 11051587 := by
  refine lucas_primality 11051587 (2 : ZMod 11051587) ?_ (fun p hp hd => ?_)
  · rw [show 11051587-1=11051586 by decide]
    reduce_mod_char
  · have decomp : 11051587-1=([2^1, 3^3, 7^1, 13^2, 173^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (11051587-1)/2=5525793 by decide]
      have val : (2 : ZMod 11051587)^5525793=11051586 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (11051587-1)/3=3683862 by decide]
      have val : (2 : ZMod 11051587)^3683862=2300645 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (11051587-1)/7=1578798 by decide]
      have val : (2 : ZMod 11051587)^1578798=3931084 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (11051587-1)/13=850122 by decide]
      have val : (2 : ZMod 11051587)^850122=9828796 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_173).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (11051587-1)/173=63882 by decide]
      have val : (2 : ZMod 11051587)^63882=3080915 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_37785317 : Nat.Prime 37785317 := by
  refine lucas_primality 37785317 (2 : ZMod 37785317) ?_ (fun p hp hd => ?_)
  · rw [show 37785317-1=37785316 by decide]
    reduce_mod_char
  · have decomp : 37785317-1=([2^2, 9446329^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (37785317-1)/2=18892658 by decide]
      have val : (2 : ZMod 37785317)^18892658=37785316 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_9446329).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (37785317-1)/9446329=4 by decide]
      have val : (2 : ZMod 37785317)^4=16 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_40644377 : Nat.Prime 40644377 := by
  refine lucas_primality 40644377 (3 : ZMod 40644377) ?_ (fun p hp hd => ?_)
  · rw [show 40644377-1=40644376 by decide]
    reduce_mod_char
  · have decomp : 40644377-1=([2^3, 71^1, 163^1, 439^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (40644377-1)/2=20322188 by decide]
      have val : (3 : ZMod 40644377)^20322188=40644376 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_71).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (40644377-1)/71=572456 by decide]
      have val : (3 : ZMod 40644377)^572456=25442710 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_163).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (40644377-1)/163=249352 by decide]
      have val : (3 : ZMod 40644377)^249352=17499756 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_439).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (40644377-1)/439=92584 by decide]
      have val : (3 : ZMod 40644377)^92584=32753870 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_41723579 : Nat.Prime 41723579 := by
  refine lucas_primality 41723579 (2 : ZMod 41723579) ?_ (fun p hp hd => ?_)
  · rw [show 41723579-1=41723578 by decide]
    reduce_mod_char
  · have decomp : 41723579-1=([2^1, 13^1, 1604753^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (41723579-1)/2=20861789 by decide]
      have val : (2 : ZMod 41723579)^20861789=41723578 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (41723579-1)/13=3209506 by decide]
      have val : (2 : ZMod 41723579)^3209506=37940 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1604753).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (41723579-1)/1604753=26 by decide]
      have val : (2 : ZMod 41723579)^26=25385285 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_45177623 : Nat.Prime 45177623 := by
  refine lucas_primality 45177623 (5 : ZMod 45177623) ?_ (fun p hp hd => ?_)
  · rw [show 45177623-1=45177622 by decide]
    reduce_mod_char
  · have decomp : 45177623-1=([2^1, 7^1, 47^1, 68659^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (45177623-1)/2=22588811 by decide]
      have val : (5 : ZMod 45177623)^22588811=45177622 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (45177623-1)/7=6453946 by decide]
      have val : (5 : ZMod 45177623)^6453946=14785330 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_47).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (45177623-1)/47=961226 by decide]
      have val : (5 : ZMod 45177623)^961226=30471126 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_68659).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (45177623-1)/68659=658 by decide]
      have val : (5 : ZMod 45177623)^658=31952649 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_55515497 : Nat.Prime 55515497 := by
  refine lucas_primality 55515497 (3 : ZMod 55515497) ?_ (fun p hp hd => ?_)
  · rw [show 55515497-1=55515496 by decide]
    reduce_mod_char
  · have decomp : 55515497-1=([2^3, 6939437^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (55515497-1)/2=27757748 by decide]
      have val : (3 : ZMod 55515497)^27757748=55515496 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_6939437).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (55515497-1)/6939437=8 by decide]
      have val : (3 : ZMod 55515497)^8=6561 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_82488781 : Nat.Prime 82488781 := by
  refine lucas_primality 82488781 (2 : ZMod 82488781) ?_ (fun p hp hd => ?_)
  · rw [show 82488781-1=82488780 by decide]
    reduce_mod_char
  · have decomp : 82488781-1=([2^2, 3^5, 5^1, 11^1, 1543^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (82488781-1)/2=41244390 by decide]
      have val : (2 : ZMod 82488781)^41244390=82488780 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (82488781-1)/3=27496260 by decide]
      have val : (2 : ZMod 82488781)^27496260=57396374 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (82488781-1)/5=16497756 by decide]
      have val : (2 : ZMod 82488781)^16497756=56830974 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (82488781-1)/11=7498980 by decide]
      have val : (2 : ZMod 82488781)^7498980=51329461 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1543).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (82488781-1)/1543=53460 by decide]
      have val : (2 : ZMod 82488781)^53460=55349264 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_83447159 : Nat.Prime 83447159 := by
  refine lucas_primality 83447159 (11 : ZMod 83447159) ?_ (fun p hp hd => ?_)
  · rw [show 83447159-1=83447158 by decide]
    reduce_mod_char
  · have decomp : 83447159-1=([2^1, 41723579^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (83447159-1)/2=41723579 by decide]
      have val : (11 : ZMod 83447159)^41723579=83447158 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_41723579).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (83447159-1)/41723579=2 by decide]
      have val : (11 : ZMod 83447159)^2=121 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_595163623 : Nat.Prime 595163623 := by
  refine lucas_primality 595163623 (3 : ZMod 595163623) ?_ (fun p hp hd => ?_)
  · rw [show 595163623-1=595163622 by decide]
    reduce_mod_char
  · have decomp : 595163623-1=([2^1, 3^1, 6173^1, 16069^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (595163623-1)/2=297581811 by decide]
      have val : (3 : ZMod 595163623)^297581811=595163622 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (595163623-1)/3=198387874 by decide]
      have val : (3 : ZMod 595163623)^198387874=44477195 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_6173).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (595163623-1)/6173=96414 by decide]
      have val : (3 : ZMod 595163623)^96414=89657013 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_16069).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (595163623-1)/16069=37038 by decide]
      have val : (3 : ZMod 595163623)^37038=191009797 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_1084262953 : Nat.Prime 1084262953 := by
  refine lucas_primality 1084262953 (5 : ZMod 1084262953) ?_ (fun p hp hd => ?_)
  · rw [show 1084262953-1=1084262952 by decide]
    reduce_mod_char
  · have decomp : 1084262953-1=([2^3, 3^1, 45177623^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1084262953-1)/2=542131476 by decide]
      have val : (5 : ZMod 1084262953)^542131476=1084262952 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1084262953-1)/3=361420984 by decide]
      have val : (5 : ZMod 1084262953)^361420984=436787980 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_45177623).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1084262953-1)/45177623=24 by decide]
      have val : (5 : ZMod 1084262953)^24=675861078 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_2020468111 : Nat.Prime 2020468111 := by
  refine lucas_primality 2020468111 (15 : ZMod 2020468111) ?_ (fun p hp hd => ?_)
  · rw [show 2020468111-1=2020468110 by decide]
    reduce_mod_char
  · have decomp : 2020468111-1=([2^1, 3^1, 5^1, 41^1, 1642657^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2020468111-1)/2=1010234055 by decide]
      have val : (15 : ZMod 2020468111)^1010234055=2020468110 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2020468111-1)/3=673489370 by decide]
      have val : (15 : ZMod 2020468111)^673489370=303610636 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2020468111-1)/5=404093622 by decide]
      have val : (15 : ZMod 2020468111)^404093622=768847112 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_41).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2020468111-1)/41=49279710 by decide]
      have val : (15 : ZMod 2020468111)^49279710=1141969197 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1642657).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2020468111-1)/1642657=1230 by decide]
      have val : (15 : ZMod 2020468111)^1230=1992014272 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_3853149761 : Nat.Prime 3853149761 := by
  refine lucas_primality 3853149761 (6 : ZMod 3853149761) ?_ (fun p hp hd => ?_)
  · rw [show 3853149761-1=3853149760 by decide]
    reduce_mod_char
  · have decomp : 3853149761-1=([2^6, 5^1, 719^1, 16747^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (3853149761-1)/2=1926574880 by decide]
      have val : (6 : ZMod 3853149761)^1926574880=3853149760 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (3853149761-1)/5=770629952 by decide]
      have val : (6 : ZMod 3853149761)^770629952=2694843562 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_719).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (3853149761-1)/719=5359040 by decide]
      have val : (6 : ZMod 3853149761)^5359040=803003822 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_16747).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (3853149761-1)/16747=230080 by decide]
      have val : (6 : ZMod 3853149761)^230080=3140195378 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_6130957841 : Nat.Prime 6130957841 := by
  refine lucas_primality 6130957841 (3 : ZMod 6130957841) ?_ (fun p hp hd => ?_)
  · rw [show 6130957841-1=6130957840 by decide]
    reduce_mod_char
  · have decomp : 6130957841-1=([2^4, 5^1, 7^1, 10948139^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6130957841-1)/2=3065478920 by decide]
      have val : (3 : ZMod 6130957841)^3065478920=6130957840 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6130957841-1)/5=1226191568 by decide]
      have val : (3 : ZMod 6130957841)^1226191568=3284402022 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6130957841-1)/7=875851120 by decide]
      have val : (3 : ZMod 6130957841)^875851120=4274928338 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_10948139).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6130957841-1)/10948139=560 by decide]
      have val : (3 : ZMod 6130957841)^560=5120004739 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_12088361983 : Nat.Prime 12088361983 := by
  refine lucas_primality 12088361983 (6 : ZMod 12088361983) ?_ (fun p hp hd => ?_)
  · rw [show 12088361983-1=12088361982 by decide]
    reduce_mod_char
  · have decomp : 12088361983-1=([2^1, 3^1, 19^1, 37^1, 2865899^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (12088361983-1)/2=6044180991 by decide]
      have val : (6 : ZMod 12088361983)^6044180991=12088361982 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (12088361983-1)/3=4029453994 by decide]
      have val : (6 : ZMod 12088361983)^4029453994=8397513223 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (12088361983-1)/19=636229578 by decide]
      have val : (6 : ZMod 12088361983)^636229578=344226990 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_37).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (12088361983-1)/37=326712486 by decide]
      have val : (6 : ZMod 12088361983)^326712486=10997485938 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2865899).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (12088361983-1)/2865899=4218 by decide]
      have val : (6 : ZMod 12088361983)^4218=6150420711 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (6 : ZMod 18533742247) ?_ (fun p hp hd => ?_)
  · rw [show 18533742247-1=18533742246 by decide]
    reduce_mod_char
  · have decomp : 18533742247-1=([2^1, 3^3, 181^1, 1896229^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (18533742247-1)/2=9266871123 by decide]
      have val : (6 : ZMod 18533742247)^9266871123=18533742246 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (18533742247-1)/3=6177914082 by decide]
      have val : (6 : ZMod 18533742247)^6177914082=17436423204 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_181).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (18533742247-1)/181=102396366 by decide]
      have val : (6 : ZMod 18533742247)^102396366=4318986892 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1896229).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (18533742247-1)/1896229=9774 by decide]
      have val : (6 : ZMod 18533742247)^9774=16378712013 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_35217776647 : Nat.Prime 35217776647 := by
  refine lucas_primality 35217776647 (5 : ZMod 35217776647) ?_ (fun p hp hd => ?_)
  · rw [show 35217776647-1=35217776646 by decide]
    reduce_mod_char
  · have decomp : 35217776647-1=([2^1, 3^5, 13^1, 83^1, 239^1, 281^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (35217776647-1)/2=17608888323 by decide]
      have val : (5 : ZMod 35217776647)^17608888323=35217776646 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (35217776647-1)/3=11739258882 by decide]
      have val : (5 : ZMod 35217776647)^11739258882=25082571018 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (35217776647-1)/13=2709059742 by decide]
      have val : (5 : ZMod 35217776647)^2709059742=175550004 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_83).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (35217776647-1)/83=424310562 by decide]
      have val : (5 : ZMod 35217776647)^424310562=2774494059 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_239).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (35217776647-1)/239=147354714 by decide]
      have val : (5 : ZMod 35217776647)^147354714=18779656933 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_281).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (35217776647-1)/281=125330166 by decide]
      have val : (5 : ZMod 35217776647)^125330166=3336085637 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_41856465617 : Nat.Prime 41856465617 := by
  refine lucas_primality 41856465617 (3 : ZMod 41856465617) ?_ (fun p hp hd => ?_)
  · rw [show 41856465617-1=41856465616 by decide]
    reduce_mod_char
  · have decomp : 41856465617-1=([2^4, 7^3, 487^1, 15661^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (41856465617-1)/2=20928232808 by decide]
      have val : (3 : ZMod 41856465617)^20928232808=41856465616 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (41856465617-1)/7=5979495088 by decide]
      have val : (3 : ZMod 41856465617)^5979495088=23738564032 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_487).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (41856465617-1)/487=85947568 by decide]
      have val : (3 : ZMod 41856465617)^85947568=1136456286 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_15661).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (41856465617-1)/15661=2672656 by decide]
      have val : (3 : ZMod 41856465617)^2672656=15604513144 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_72174509311 : Nat.Prime 72174509311 := by
  refine lucas_primality 72174509311 (3 : ZMod 72174509311) ?_ (fun p hp hd => ?_)
  · rw [show 72174509311-1=72174509310 by decide]
    reduce_mod_char
  · have decomp : 72174509311-1=([2^1, 3^1, 5^1, 11299^1, 212923^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (72174509311-1)/2=36087254655 by decide]
      have val : (3 : ZMod 72174509311)^36087254655=72174509310 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (72174509311-1)/3=24058169770 by decide]
      have val : (3 : ZMod 72174509311)^24058169770=71987122831 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (72174509311-1)/5=14434901862 by decide]
      have val : (3 : ZMod 72174509311)^14434901862=6274455588 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_11299).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (72174509311-1)/11299=6387690 by decide]
      have val : (3 : ZMod 72174509311)^6387690=69675192832 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_212923).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (72174509311-1)/212923=338970 by decide]
      have val : (3 : ZMod 72174509311)^338970=58831265374 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_220714482277 : Nat.Prime 220714482277 := by
  refine lucas_primality 220714482277 (5 : ZMod 220714482277) ?_ (fun p hp hd => ?_)
  · rw [show 220714482277-1=220714482276 by decide]
    reduce_mod_char
  · have decomp : 220714482277-1=([2^2, 3^2, 6130957841^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (220714482277-1)/2=110357241138 by decide]
      have val : (5 : ZMod 220714482277)^110357241138=220714482276 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (220714482277-1)/3=73571494092 by decide]
      have val : (5 : ZMod 220714482277)^73571494092=166694823829 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_6130957841).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (220714482277-1)/6130957841=36 by decide]
      have val : (5 : ZMod 220714482277)^36=74934897711 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_primality 733803839347 (2 : ZMod 733803839347) ?_ (fun p hp hd => ?_)
  · rw [show 733803839347-1=733803839346 by decide]
    reduce_mod_char
  · have decomp : 733803839347-1=([2^1, 3^1, 2203^1, 55515497^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (733803839347-1)/2=366901919673 by decide]
      have val : (2 : ZMod 733803839347)^366901919673=733803839346 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (733803839347-1)/3=244601279782 by decide]
      have val : (2 : ZMod 733803839347)^244601279782=401179229705 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2203).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (733803839347-1)/2203=333092982 by decide]
      have val : (2 : ZMod 733803839347)^333092982=589562106673 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_55515497).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (733803839347-1)/55515497=13218 by decide]
      have val : (2 : ZMod 733803839347)^13218=232562832822 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_2084307205027 : Nat.Prime 2084307205027 := by
  refine lucas_primality 2084307205027 (3 : ZMod 2084307205027) ?_ (fun p hp hd => ?_)
  · rw [show 2084307205027-1=2084307205026 by decide]
    reduce_mod_char
  · have decomp : 2084307205027-1=([2^1, 3^1, 17^1, 43^2, 11051587^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2084307205027-1)/2=1042153602513 by decide]
      have val : (3 : ZMod 2084307205027)^1042153602513=2084307205026 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2084307205027-1)/3=694769068342 by decide]
      have val : (3 : ZMod 2084307205027)^694769068342=816249997081 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2084307205027-1)/17=122606306178 by decide]
      have val : (3 : ZMod 2084307205027)^122606306178=531963867805 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_43).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2084307205027-1)/43=48472260582 by decide]
      have val : (3 : ZMod 2084307205027)^48472260582=463518304029 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_11051587).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2084307205027-1)/11051587=188598 by decide]
      have val : (3 : ZMod 2084307205027)^188598=1133227405150 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_7871739519977 : Nat.Prime 7871739519977 := by
  refine lucas_primality 7871739519977 (3 : ZMod 7871739519977) ?_ (fun p hp hd => ?_)
  · rw [show 7871739519977-1=7871739519976 by decide]
    reduce_mod_char
  · have decomp : 7871739519977-1=([2^3, 26041^1, 37785317^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (7871739519977-1)/2=3935869759988 by decide]
      have val : (3 : ZMod 7871739519977)^3935869759988=7871739519976 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_26041).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (7871739519977-1)/26041=302282536 by decide]
      have val : (3 : ZMod 7871739519977)^302282536=2377914622235 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_37785317).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (7871739519977-1)/37785317=208328 by decide]
      have val : (3 : ZMod 7871739519977)^208328=6219481328172 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_17338437577121 : Nat.Prime 17338437577121 := by
  refine lucas_primality 17338437577121 (3 : ZMod 17338437577121) ?_ (fun p hp hd => ?_)
  · rw [show 17338437577121-1=17338437577120 by decide]
    reduce_mod_char
  · have decomp : 17338437577121-1=([2^5, 5^1, 11^1, 1217^1, 8094811^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (17338437577121-1)/2=8669218788560 by decide]
      have val : (3 : ZMod 17338437577121)^8669218788560=17338437577120 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (17338437577121-1)/5=3467687515424 by decide]
      have val : (3 : ZMod 17338437577121)^3467687515424=2574027711058 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (17338437577121-1)/11=1576221597920 by decide]
      have val : (3 : ZMod 17338437577121)^1576221597920=3790690569776 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1217).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (17338437577121-1)/1217=14246867360 by decide]
      have val : (3 : ZMod 17338437577121)^14246867360=2082178703022 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_8094811).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (17338437577121-1)/8094811=2141920 by decide]
      have val : (3 : ZMod 17338437577121)^2141920=9092198128332 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_25353082741699 : Nat.Prime 25353082741699 := by
  refine lucas_primality 25353082741699 (2 : ZMod 25353082741699) ?_ (fun p hp hd => ?_)
  · rw [show 25353082741699-1=25353082741698 by decide]
    reduce_mod_char
  · have decomp : 25353082741699-1=([2^1, 3^2, 16879^1, 83447159^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (25353082741699-1)/2=12676541370849 by decide]
      have val : (2 : ZMod 25353082741699)^12676541370849=25353082741698 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (25353082741699-1)/3=8451027580566 by decide]
      have val : (2 : ZMod 25353082741699)^8451027580566=11446870217152 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_16879).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (25353082741699-1)/16879=1502048862 by decide]
      have val : (2 : ZMod 25353082741699)^1502048862=16882630707669 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_83447159).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (25353082741699-1)/83447159=303822 by decide]
      have val : (2 : ZMod 25353082741699)^303822=18800649653813 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_31618624099079 : Nat.Prime 31618624099079 := by
  refine lucas_primality 31618624099079 (17 : ZMod 31618624099079) ?_ (fun p hp hd => ?_)
  · rw [show 31618624099079-1=31618624099078 by decide]
    reduce_mod_char
  · have decomp : 31618624099079-1=([2^1, 1789^1, 10079^1, 876769^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (31618624099079-1)/2=15809312049539 by decide]
      have val : (17 : ZMod 31618624099079)^15809312049539=31618624099078 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1789).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (31618624099079-1)/1789=17673909502 by decide]
      have val : (17 : ZMod 31618624099079)^17673909502=29562617958060 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_10079).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (31618624099079-1)/10079=3137079482 by decide]
      have val : (17 : ZMod 31618624099079)^3137079482=2567499220655 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_876769).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (31618624099079-1)/876769=36062662 by decide]
      have val : (17 : ZMod 31618624099079)^36062662=2430134149481 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_47967509597083 : Nat.Prime 47967509597083 := by
  refine lucas_primality 47967509597083 (2 : ZMod 47967509597083) ?_ (fun p hp hd => ?_)
  · rw [show 47967509597083-1=47967509597082 by decide]
    reduce_mod_char
  · have decomp : 47967509597083-1=([2^1, 3^1, 191^1, 41856465617^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (47967509597083-1)/2=23983754798541 by decide]
      have val : (2 : ZMod 47967509597083)^23983754798541=47967509597082 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (47967509597083-1)/3=15989169865694 by decide]
      have val : (2 : ZMod 47967509597083)^15989169865694=33577288281943 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_191).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (47967509597083-1)/191=251138793702 by decide]
      have val : (2 : ZMod 47967509597083)^251138793702=29232424820444 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_41856465617).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (47967509597083-1)/41856465617=1146 by decide]
      have val : (2 : ZMod 47967509597083)^1146=37923999670096 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun p hp hd => ?_)
  · rw [show 67280421310721-1=67280421310720 by decide]
    reduce_mod_char
  · have decomp : 67280421310721-1=([2^8, 5^1, 47^1, 373^1, 2998279^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (67280421310721-1)/2=33640210655360 by decide]
      have val : (3 : ZMod 67280421310721)^33640210655360=67280421310720 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (67280421310721-1)/5=13456084262144 by decide]
      have val : (3 : ZMod 67280421310721)^13456084262144=8348471219631 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_47).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (67280421310721-1)/47=1431498325760 by decide]
      have val : (3 : ZMod 67280421310721)^1431498325760=29801263682154 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_373).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (67280421310721-1)/373=180376464640 by decide]
      have val : (3 : ZMod 67280421310721)^180376464640=65541179653181 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2998279).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (67280421310721-1)/2998279=22439680 by decide]
      have val : (3 : ZMod 67280421310721)^22439680=61150258807256 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_primality 116503103764643 (2 : ZMod 116503103764643) ?_ (fun p hp hd => ?_)
  · rw [show 116503103764643-1=116503103764642 by decide]
    reduce_mod_char
  · have decomp : 116503103764643-1=([2^1, 7^1, 449^1, 18533742247^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (116503103764643-1)/2=58251551882321 by decide]
      have val : (2 : ZMod 116503103764643)^58251551882321=116503103764642 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (116503103764643-1)/7=16643300537806 by decide]
      have val : (2 : ZMod 116503103764643)^16643300537806=10593569056013 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_449).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (116503103764643-1)/449=259472391458 by decide]
      have val : (2 : ZMod 116503103764643)^259472391458=12829831376547 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_18533742247).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (116503103764643-1)/18533742247=6286 by decide]
      have val : (2 : ZMod 116503103764643)^6286=65489195555553 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_1143290228161321 : Nat.Prime 1143290228161321 := by
  refine lucas_primality 1143290228161321 (26 : ZMod 1143290228161321) ?_ (fun p hp hd => ?_)
  · rw [show 1143290228161321-1=1143290228161320 by decide]
    reduce_mod_char
  · have decomp : 1143290228161321-1=([2^3, 3^2, 5^1, 29^1, 101^1, 1084262953^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1143290228161321-1)/2=571645114080660 by decide]
      have val : (26 : ZMod 1143290228161321)^571645114080660=1143290228161320 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1143290228161321-1)/3=381096742720440 by decide]
      have val : (26 : ZMod 1143290228161321)^381096742720440=260577257675551 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1143290228161321-1)/5=228658045632264 by decide]
      have val : (26 : ZMod 1143290228161321)^228658045632264=370779449339579 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_29).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1143290228161321-1)/29=39423800971080 by decide]
      have val : (26 : ZMod 1143290228161321)^39423800971080=2679938418296 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_101).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1143290228161321-1)/101=11319705229320 by decide]
      have val : (26 : ZMod 1143290228161321)^11319705229320=819007317473738 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1084262953).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1143290228161321-1)/1084262953=1054440 by decide]
      have val : (26 : ZMod 1143290228161321)^1054440=373054224392078 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  refine lucas_primality 1238926361552897 (3 : ZMod 1238926361552897) ?_ (fun p hp hd => ?_)
  · rw [show 1238926361552897-1=1238926361552896 by decide]
    reduce_mod_char
  · have decomp : 1238926361552897-1=([2^11, 157^1, 3853149761^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1238926361552897-1)/2=619463180776448 by decide]
      have val : (3 : ZMod 1238926361552897)^619463180776448=1238926361552896 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_157).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1238926361552897-1)/157=7891250710528 by decide]
      have val : (3 : ZMod 1238926361552897)^7891250710528=196133765836405 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3853149761).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1238926361552897-1)/3853149761=321536 by decide]
      have val : (3 : ZMod 1238926361552897)^321536=437771075092802 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_1396485827368091 : Nat.Prime 1396485827368091 := by
  refine lucas_primality 1396485827368091 (2 : ZMod 1396485827368091) ?_ (fun p hp hd => ?_)
  · rw [show 1396485827368091-1=1396485827368090 by decide]
    reduce_mod_char
  · have decomp : 1396485827368091-1=([2^1, 5^1, 67^1, 2084307205027^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1396485827368091-1)/2=698242913684045 by decide]
      have val : (2 : ZMod 1396485827368091)^698242913684045=1396485827368090 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1396485827368091-1)/5=279297165473618 by decide]
      have val : (2 : ZMod 1396485827368091)^279297165473618=1346772324616554 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_67).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1396485827368091-1)/67=20843072050270 by decide]
      have val : (2 : ZMod 1396485827368091)^20843072050270=330049883806726 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2084307205027).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1396485827368091-1)/2084307205027=670 by decide]
      have val : (2 : ZMod 1396485827368091)^670=662764787696835 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_2324748392237119 : Nat.Prime 2324748392237119 := by
  refine lucas_primality 2324748392237119 (3 : ZMod 2324748392237119) ?_ (fun p hp hd => ?_)
  · rw [show 2324748392237119-1=2324748392237118 by decide]
    reduce_mod_char
  · have decomp : 2324748392237119-1=([2^1, 3^1, 509^1, 1279^1, 595163623^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2324748392237119-1)/2=1162374196118559 by decide]
      have val : (3 : ZMod 2324748392237119)^1162374196118559=2324748392237118 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2324748392237119-1)/3=774916130745706 by decide]
      have val : (3 : ZMod 2324748392237119)^774916130745706=2005802508725921 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_509).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2324748392237119-1)/509=4567285642902 by decide]
      have val : (3 : ZMod 2324748392237119)^4567285642902=1502591593600936 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1279).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2324748392237119-1)/1279=1817629704642 by decide]
      have val : (3 : ZMod 2324748392237119)^1817629704642=1249622923650948 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_595163623).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (2324748392237119-1)/595163623=3906066 by decide]
      have val : (3 : ZMod 2324748392237119)^3906066=1891116689477193 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_9243081088796207 : Nat.Prime 9243081088796207 := by
  refine lucas_primality 9243081088796207 (5 : ZMod 9243081088796207) ?_ (fun p hp hd => ?_)
  · rw [show 9243081088796207-1=9243081088796206 by decide]
    reduce_mod_char
  · have decomp : 9243081088796207-1=([2^1, 20939^1, 220714482277^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (9243081088796207-1)/2=4621540544398103 by decide]
      have val : (5 : ZMod 9243081088796207)^4621540544398103=9243081088796206 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_20939).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (9243081088796207-1)/20939=441428964554 by decide]
      have val : (5 : ZMod 9243081088796207)^441428964554=3274814531707971 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_220714482277).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (9243081088796207-1)/220714482277=41878 by decide]
      have val : (5 : ZMod 9243081088796207)^41878=8281156340241577 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_47024113654586987 : Nat.Prime 47024113654586987 := by
  refine lucas_primality 47024113654586987 (2 : ZMod 47024113654586987) ?_ (fun p hp hd => ?_)
  · rw [show 47024113654586987-1=47024113654586986 by decide]
    reduce_mod_char
  · have decomp : 47024113654586987-1=([2^1, 431^1, 1549^1, 35217776647^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (47024113654586987-1)/2=23512056827293493 by decide]
      have val : (2 : ZMod 47024113654586987)^23512056827293493=47024113654586986 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_431).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (47024113654586987-1)/431=109104672052406 by decide]
      have val : (2 : ZMod 47024113654586987)^109104672052406=38612676356179184 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1549).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (47024113654586987-1)/1549=30357723469714 by decide]
      have val : (2 : ZMod 47024113654586987)^30357723469714=44476910549215846 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_35217776647).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (47024113654586987-1)/35217776647=1335238 by decide]
      have val : (2 : ZMod 47024113654586987)^1335238=13633281727287319 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_53531740710344629 : Nat.Prime 53531740710344629 := by
  refine lucas_primality 53531740710344629 (2 : ZMod 53531740710344629) ?_ (fun p hp hd => ?_)
  · rw [show 53531740710344629-1=53531740710344628 by decide]
    reduce_mod_char
  · have decomp : 53531740710344629-1=([2^2, 3^2, 31^1, 47967509597083^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (53531740710344629-1)/2=26765870355172314 by decide]
      have val : (2 : ZMod 53531740710344629)^26765870355172314=53531740710344628 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (53531740710344629-1)/3=17843913570114876 by decide]
      have val : (2 : ZMod 53531740710344629)^17843913570114876=49736305297245227 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_31).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (53531740710344629-1)/31=1726830345494988 by decide]
      have val : (2 : ZMod 53531740710344629)^1726830345494988=16605071451611000 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_47967509597083).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (53531740710344629-1)/47967509597083=1116 by decide]
      have val : (2 : ZMod 53531740710344629)^1116=14063722605752058 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine lucas_primality 59649589127497217 (3 : ZMod 59649589127497217) ?_ (fun p hp hd => ?_)
  · rw [show 59649589127497217-1=59649589127497216 by decide]
    reduce_mod_char
  · have decomp : 59649589127497217-1=([2^9, 116503103764643^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (59649589127497217-1)/2=29824794563748608 by decide]
      have val : (3 : ZMod 59649589127497217)^29824794563748608=59649589127497216 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_116503103764643).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (59649589127497217-1)/116503103764643=512 by decide]
      have val : (3 : ZMod 59649589127497217)^512=20416608684428934 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_324942424281449593 : Nat.Prime 324942424281449593 := by
  refine lucas_primality 324942424281449593 (5 : ZMod 324942424281449593) ?_ (fun p hp hd => ?_)
  · rw [show 324942424281449593-1=324942424281449592 by decide]
    reduce_mod_char
  · have decomp : 324942424281449593-1=([2^3, 3^1, 17^1, 509^1, 933019^1, 1677019^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (324942424281449593-1)/2=162471212140724796 by decide]
      have val : (5 : ZMod 324942424281449593)^162471212140724796=324942424281449592 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (324942424281449593-1)/3=108314141427149864 by decide]
      have val : (5 : ZMod 324942424281449593)^108314141427149864=65772108227804359 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_17).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (324942424281449593-1)/17=19114260251849976 by decide]
      have val : (5 : ZMod 324942424281449593)^19114260251849976=254677916471173962 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_509).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (324942424281449593-1)/509=638393760867288 by decide]
      have val : (5 : ZMod 324942424281449593)^638393760867288=115015241058569542 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_933019).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (324942424281449593-1)/933019=348269889768 by decide]
      have val : (5 : ZMod 324942424281449593)^348269889768=252541364883402778 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1677019).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (324942424281449593-1)/1677019=193761921768 by decide]
      have val : (5 : ZMod 324942424281449593)^193761921768=170019919111461894 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_514601075709020317 : Nat.Prime 514601075709020317 := by
  refine lucas_primality 514601075709020317 (5 : ZMod 514601075709020317) ?_ (fun p hp hd => ?_)
  · rw [show 514601075709020317-1=514601075709020316 by decide]
    reduce_mod_char
  · have decomp : 514601075709020317-1=([2^2, 3^1, 594163^1, 72174509311^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (514601075709020317-1)/2=257300537854510158 by decide]
      have val : (5 : ZMod 514601075709020317)^257300537854510158=514601075709020316 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (514601075709020317-1)/3=171533691903006772 by decide]
      have val : (5 : ZMod 514601075709020317)^171533691903006772=438749284914366265 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_594163).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (514601075709020317-1)/594163=866094111732 by decide]
      have val : (5 : ZMod 514601075709020317)^866094111732=197425446633603873 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_72174509311).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (514601075709020317-1)/72174509311=7129956 by decide]
      have val : (5 : ZMod 514601075709020317)^7129956=55924812741494580 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_1392542208042011209 : Nat.Prime 1392542208042011209 := by
  refine lucas_primality 1392542208042011209 (11 : ZMod 1392542208042011209) ?_ (fun p hp hd => ?_)
  · rw [show 1392542208042011209-1=1392542208042011208 by decide]
    reduce_mod_char
  · have decomp : 1392542208042011209-1=([2^3, 3^5, 7^1, 13^1, 7871739519977^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1392542208042011209-1)/2=696271104021005604 by decide]
      have val : (11 : ZMod 1392542208042011209)^696271104021005604=1392542208042011208 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1392542208042011209-1)/3=464180736014003736 by decide]
      have val : (11 : ZMod 1392542208042011209)^464180736014003736=1323889047360435787 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1392542208042011209-1)/7=198934601148858744 by decide]
      have val : (11 : ZMod 1392542208042011209)^198934601148858744=1390275753655900737 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1392542208042011209-1)/13=107118631387847016 by decide]
      have val : (11 : ZMod 1392542208042011209)^107118631387847016=33292975013445151 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7871739519977).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1392542208042011209-1)/7871739519977=176904 by decide]
      have val : (11 : ZMod 1392542208042011209)^176904=550938922105417704 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_43226490359557706629 : Nat.Prime 43226490359557706629 := by
  refine lucas_primality 43226490359557706629 (6 : ZMod 43226490359557706629) ?_ (fun p hp hd => ?_)
  · rw [show 43226490359557706629-1=43226490359557706628 by decide]
    reduce_mod_char
  · have decomp : 43226490359557706629-1=([2^2, 3^1, 7^1, 514601075709020317^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (43226490359557706629-1)/2=21613245179778853314 by decide]
      have val : (6 : ZMod 43226490359557706629)^21613245179778853314=43226490359557706628 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (43226490359557706629-1)/3=14408830119852568876 by decide]
      have val : (6 : ZMod 43226490359557706629)^14408830119852568876=23321521480458498031 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (43226490359557706629-1)/7=6175212908508243804 by decide]
      have val : (6 : ZMod 43226490359557706629)^6175212908508243804=17041345775394143267 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_514601075709020317).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (43226490359557706629-1)/514601075709020317=84 by decide]
      have val : (6 : ZMod 43226490359557706629)^84=39319430621849626919 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_407477800048937789623 : Nat.Prime 407477800048937789623 := by
  refine lucas_primality 407477800048937789623 (3 : ZMod 407477800048937789623) ?_ (fun p hp hd => ?_)
  · rw [show 407477800048937789623-1=407477800048937789622 by decide]
    reduce_mod_char
  · have decomp : 407477800048937789623-1=([2^1, 3^1, 11^1, 19^1, 324942424281449593^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (407477800048937789623-1)/2=203738900024468894811 by decide]
      have val : (3 : ZMod 407477800048937789623)^203738900024468894811=407477800048937789622 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (407477800048937789623-1)/3=135825933349645929874 by decide]
      have val : (3 : ZMod 407477800048937789623)^135825933349645929874=41491286288611515749 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (407477800048937789623-1)/11=37043436368085253602 by decide]
      have val : (3 : ZMod 407477800048937789623)^37043436368085253602=113231308117293443773 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (407477800048937789623-1)/19=21446200002575673138 by decide]
      have val : (3 : ZMod 407477800048937789623)^21446200002575673138=82574338595000788048 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_324942424281449593).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (407477800048937789623-1)/324942424281449593=1254 by decide]
      have val : (3 : ZMod 407477800048937789623)^1254=68414927720473218444 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_3088888502468305782559 : Nat.Prime 3088888502468305782559 := by
  refine lucas_primality 3088888502468305782559 (3 : ZMod 3088888502468305782559) ?_ (fun p hp hd => ?_)
  · rw [show 3088888502468305782559-1=3088888502468305782558 by decide]
    reduce_mod_char
  · have decomp : 3088888502468305782559-1=([2^1, 3^1, 59^1, 163^1, 53531740710344629^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (3088888502468305782559-1)/2=1544444251234152891279 by decide]
      have val : (3 : ZMod 3088888502468305782559)^1544444251234152891279=3088888502468305782558 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (3088888502468305782559-1)/3=1029629500822768594186 by decide]
      have val : (3 : ZMod 3088888502468305782559)^1029629500822768594186=2081725841242469844709 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_59).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (3088888502468305782559-1)/59=52354042414717047162 by decide]
      have val : (3 : ZMod 3088888502468305782559)^52354042414717047162=1085021225790776338985 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_163).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (3088888502468305782559-1)/163=18950236211461998666 by decide]
      have val : (3 : ZMod 3088888502468305782559)^18950236211461998666=2082890785650588597024 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_53531740710344629).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (3088888502468305782559-1)/53531740710344629=57702 by decide]
      have val : (3 : ZMod 3088888502468305782559)^57702=2525586486160931204188 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  refine lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721) ?_ (fun p hp hd => ?_)
  · rw [show 5704689200685129054721-1=5704689200685129054720 by decide]
    reduce_mod_char
  · have decomp : 5704689200685129054721-1=([2^9, 3^5, 5^1, 12497^1, 733803839347^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (5704689200685129054721-1)/2=2852344600342564527360 by decide]
      have val : (21 : ZMod 5704689200685129054721)^2852344600342564527360=5704689200685129054720 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (5704689200685129054721-1)/3=1901563066895043018240 by decide]
      have val : (21 : ZMod 5704689200685129054721)^1901563066895043018240=2079877874432748107725 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (5704689200685129054721-1)/5=1140937840137025810944 by decide]
      have val : (21 : ZMod 5704689200685129054721)^1140937840137025810944=10029027896913374990 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_12497).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (5704689200685129054721-1)/12497=456484692380981760 by decide]
      have val : (21 : ZMod 5704689200685129054721)^456484692380981760=1509085296944985134886 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_733803839347).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (5704689200685129054721-1)/733803839347=7774133760 by decide]
      have val : (21 : ZMod 5704689200685129054721)^7774133760=5188443542004454288865 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_13793476527666135489124403358859 : Nat.Prime 13793476527666135489124403358859 := by
  refine lucas_primality 13793476527666135489124403358859 (10 : ZMod 13793476527666135489124403358859) ?_ (fun p hp hd => ?_)
  · rw [show 13793476527666135489124403358859-1=13793476527666135489124403358858 by decide]
    reduce_mod_char
  · have decomp : 13793476527666135489124403358859-1=([2^1, 3^2, 11^1, 23^1, 227489^1, 283139^1, 47024113654586987^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (13793476527666135489124403358859-1)/2=6896738263833067744562201679429 by decide]
      have val : (10 : ZMod 13793476527666135489124403358859)^6896738263833067744562201679429=13793476527666135489124403358858 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (13793476527666135489124403358859-1)/3=4597825509222045163041467786286 by decide]
      have val : (10 : ZMod 13793476527666135489124403358859)^4597825509222045163041467786286=10796012492390473402643067675331 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (13793476527666135489124403358859-1)/11=1253952411606012317193127578078 by decide]
      have val : (10 : ZMod 13793476527666135489124403358859)^1253952411606012317193127578078=7919177613622737397690341699587 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_23).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (13793476527666135489124403358859-1)/23=599716370768092847353234928646 by decide]
      have val : (10 : ZMod 13793476527666135489124403358859)^599716370768092847353234928646=1559568729434184588177402769735 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_227489).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (13793476527666135489124403358859-1)/227489=60633597790073961770126922 by decide]
      have val : (10 : ZMod 13793476527666135489124403358859)^60633597790073961770126922=11575590178212355681824125070567 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_283139).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (13793476527666135489124403358859-1)/283139=48716271964180616196018222 by decide]
      have val : (10 : ZMod 13793476527666135489124403358859)^48716271964180616196018222=13539153084381158105835038061336 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_47024113654586987).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (13793476527666135489124403358859-1)/47024113654586987=293327730299934 by decide]
      have val : (10 : ZMod 13793476527666135489124403358859)^293327730299934=3708797786746736786605149475898 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 := by
  refine lucas_primality 1057372046781162536274034354686893329625329 (11 : ZMod 1057372046781162536274034354686893329625329) ?_ (fun p hp hd => ?_)
  · rw [show 1057372046781162536274034354686893329625329-1=1057372046781162536274034354686893329625328 by decide]
    reduce_mod_char
  · have decomp : 1057372046781162536274034354686893329625329-1=([2^4, 3^1, 8861^1, 10608557^1, 25353082741699^1, 9243081088796207^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1057372046781162536274034354686893329625329-1)/2=528686023390581268137017177343446664812664 by decide]
      have val : (11 : ZMod 1057372046781162536274034354686893329625329)^528686023390581268137017177343446664812664=1057372046781162536274034354686893329625328 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1057372046781162536274034354686893329625329-1)/3=352457348927054178758011451562297776541776 by decide]
      have val : (11 : ZMod 1057372046781162536274034354686893329625329)^352457348927054178758011451562297776541776=160474962978667992703038656428413028193196 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_8861).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1057372046781162536274034354686893329625329-1)/8861=119328749213538261626682581501737200048 by decide]
      have val : (11 : ZMod 1057372046781162536274034354686893329625329)^119328749213538261626682581501737200048=15232208216323023451556138488548192984933 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_10608557).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1057372046781162536274034354686893329625329-1)/10608557=99671618560484949675439775144432304 by decide]
      have val : (11 : ZMod 1057372046781162536274034354686893329625329)^99671618560484949675439775144432304=851240748266619279167998037388979638769636 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_25353082741699).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1057372046781162536274034354686893329625329-1)/25353082741699=41705857135947811173358677072 by decide]
      have val : (11 : ZMod 1057372046781162536274034354686893329625329)^41705857135947811173358677072=548463805533731029726519354001654982196398 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_9243081088796207).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (1057372046781162536274034354686893329625329-1)/9243081088796207=114396058697660058174591504 by decide]
      have val : (11 : ZMod 1057372046781162536274034354686893329625329)^114396058697660058174591504=295674233794780180395211982415116020361957 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_6858383112618019943789085627966716441736433191317 : Nat.Prime 6858383112618019943789085627966716441736433191317 := by
  refine lucas_primality 6858383112618019943789085627966716441736433191317 (2 : ZMod 6858383112618019943789085627966716441736433191317) ?_ (fun p hp hd => ?_)
  · rw [show 6858383112618019943789085627966716441736433191317-1=6858383112618019943789085627966716441736433191316 by decide]
    reduce_mod_char
  · have decomp : 6858383112618019943789085627966716441736433191317-1=([2^2, 11^1, 13^1, 1827937^1, 2020468111^1, 1396485827368091^1, 2324748392237119^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6858383112618019943789085627966716441736433191317-1)/2=3429191556309009971894542813983358220868216595658 by decide]
      have val : (2 : ZMod 6858383112618019943789085627966716441736433191317)^3429191556309009971894542813983358220868216595658=6858383112618019943789085627966716441736433191316 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_11).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6858383112618019943789085627966716441736433191317-1)/11=623489373874365449435371420724246949248766653756 by decide]
      have val : (2 : ZMod 6858383112618019943789085627966716441736433191317)^623489373874365449435371420724246949248766653756=1524114007898601288920271074361284289461691778415 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6858383112618019943789085627966716441736433191317-1)/13=527567931739847687983775817535901264748956399332 by decide]
      have val : (2 : ZMod 6858383112618019943789085627966716441736433191317)^527567931739847687983775817535901264748956399332=3540869497961368556541634824948595480874734220533 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1827937).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6858383112618019943789085627966716441736433191317-1)/1827937=3751980025907905985703602272926647057166868 by decide]
      have val : (2 : ZMod 6858383112618019943789085627966716441736433191317)^3751980025907905985703602272926647057166868=4668866237735447058593323283527768643875903511473 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2020468111).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6858383112618019943789085627966716441736433191317-1)/2020468111=3394452540616227495504919467628616506156 by decide]
      have val : (2 : ZMod 6858383112618019943789085627966716441736433191317)^3394452540616227495504919467628616506156=2493740922664954647196195741816734576505684472984 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1396485827368091).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6858383112618019943789085627966716441736433191317-1)/1396485827368091=4911172729582067904928685445780476 by decide]
      have val : (2 : ZMod 6858383112618019943789085627966716441736433191317)^4911172729582067904928685445780476=6473569865026091891118402395272311181649418015168 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2324748392237119).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (6858383112618019943789085627966716441736433191317-1)/2324748392237119=2950161460706789730037913003520364 by decide]
      have val : (2 : ZMod 6858383112618019943789085627966716441736433191317)^2950161460706789730037913003520364=4303883149006320675026614258590116262887128323907 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_7455602825647884208337395736200454918783366342657 : Nat.Prime 7455602825647884208337395736200454918783366342657 := by
  refine lucas_primality 7455602825647884208337395736200454918783366342657 (3 : ZMod 7455602825647884208337395736200454918783366342657) ?_ (fun p hp hd => ?_)
  · rw [show 7455602825647884208337395736200454918783366342657-1=7455602825647884208337395736200454918783366342656 by decide]
    reduce_mod_char
  · have decomp : 7455602825647884208337395736200454918783366342657-1=([2^11, 19^1, 47^1, 82488781^1, 1143290228161321^1, 43226490359557706629^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (7455602825647884208337395736200454918783366342657-1)/2=3727801412823942104168697868100227459391683171328 by decide]
      have val : (3 : ZMod 7455602825647884208337395736200454918783366342657)^3727801412823942104168697868100227459391683171328=7455602825647884208337395736200454918783366342656 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_19).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (7455602825647884208337395736200454918783366342657-1)/19=392400148718309695175652407168444995725440333824 by decide]
      have val : (3 : ZMod 7455602825647884208337395736200454918783366342657)^392400148718309695175652407168444995725440333824=2639299873746421553157559926558218531054539232441 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_47).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (7455602825647884208337395736200454918783366342657-1)/47=158629847354210302305050973110647976995390773248 by decide]
      have val : (3 : ZMod 7455602825647884208337395736200454918783366342657)^158629847354210302305050973110647976995390773248=3529220583469065669953047982269703888410914379642 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_82488781).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (7455602825647884208337395736200454918783366342657-1)/82488781=90383234365505828099670859922156625381376 by decide]
      have val : (3 : ZMod 7455602825647884208337395736200454918783366342657)^90383234365505828099670859922156625381376=3142289230055789257295498867157963154829087109647 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1143290228161321).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (7455602825647884208337395736200454918783366342657-1)/1143290228161321=6521181273138530424116784167643136 by decide]
      have val : (3 : ZMod 7455602825647884208337395736200454918783366342657)^6521181273138530424116784167643136=6546000188509825874669636031994195250534297142415 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_43226490359557706629).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (7455602825647884208337395736200454918783366342657-1)/43226490359557706629=172477634978741538593286129664 by decide]
      have val : (3 : ZMod 7455602825647884208337395736200454918783366342657)^172477634978741538593286129664=7144772527399820084901356947992160934279684350065 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := by
  refine lucas_primality 93461639715357977769163558199606896584051237541638188580280321 (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321) ?_ (fun p hp hd => ?_)
  · rw [show 93461639715357977769163558199606896584051237541638188580280321-1=93461639715357977769163558199606896584051237541638188580280320 by decide]
    reduce_mod_char
  · have decomp : 93461639715357977769163558199606896584051237541638188580280321-1=([2^11, 3^1, 5^1, 7^1, 13^1, 31618624099079^1, 1057372046781162536274034354686893329625329^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (93461639715357977769163558199606896584051237541638188580280321-1)/2=46730819857678988884581779099803448292025618770819094290140160 by decide]
      have val : (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321)^46730819857678988884581779099803448292025618770819094290140160=93461639715357977769163558199606896584051237541638188580280320 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (93461639715357977769163558199606896584051237541638188580280321-1)/3=31153879905119325923054519399868965528017079180546062860093440 by decide]
      have val : (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321)^31153879905119325923054519399868965528017079180546062860093440=28371365154748204329598688902694283949698693760514773870340218 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_5).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (93461639715357977769163558199606896584051237541638188580280321-1)/5=18692327943071595553832711639921379316810247508327637716056064 by decide]
      have val : (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321)^18692327943071595553832711639921379316810247508327637716056064=75553568294268011048847627173077906074914357778134682555963481 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_7).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (93461639715357977769163558199606896584051237541638188580280321-1)/7=13351662816479711109880508314229556654864462505948312654325760 by decide]
      have val : (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321)^13351662816479711109880508314229556654864462505948312654325760=72135576560597045413906449855946325664771283489110656611815884 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (93461639715357977769163558199606896584051237541638188580280321-1)/13=7189356901181382905320273707662068968003941349356783736944640 by decide]
      have val : (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321)^7189356901181382905320273707662068968003941349356783736944640=52413399219389955318298865482450002459232661006166653981543094 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_31618624099079).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (93461639715357977769163558199606896584051237541638188580280321-1)/31618624099079=2955904704217675493404788519214304040834199726080 by decide]
      have val : (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321)^2955904704217675493404788519214304040834199726080=63221658741807049267040691066550635688362357051848172807468675 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1057372046781162536274034354686893329625329).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (93461639715357977769163558199606896584051237541638188580280321-1)/1057372046781162536274034354686893329625329=88390496041457326080 by decide]
      have val : (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321)^88390496041457326080=68100028649975611360377716467323995260385345866945090957664176 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_16975143302271505426897585653131126520182328037821729720833840187223 : Nat.Prime 16975143302271505426897585653131126520182328037821729720833840187223 := by
  refine lucas_primality 16975143302271505426897585653131126520182328037821729720833840187223 (3 : ZMod 16975143302271505426897585653131126520182328037821729720833840187223) ?_ (fun p hp hd => ?_)
  · rw [show 16975143302271505426897585653131126520182328037821729720833840187223-1=16975143302271505426897585653131126520182328037821729720833840187222 by decide]
    reduce_mod_char
  · have decomp : 16975143302271505426897585653131126520182328037821729720833840187223-1=([2^1, 3^3, 13^1, 1531^1, 173897^1, 1746751^1, 12088361983^1, 1392542208042011209^1, 3088888502468305782559^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (16975143302271505426897585653131126520182328037821729720833840187223-1)/2=8487571651135752713448792826565563260091164018910864860416920093611 by decide]
      have val : (3 : ZMod 16975143302271505426897585653131126520182328037821729720833840187223)^8487571651135752713448792826565563260091164018910864860416920093611=16975143302271505426897585653131126520182328037821729720833840187222 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (16975143302271505426897585653131126520182328037821729720833840187223-1)/3=5658381100757168475632528551043708840060776012607243240277946729074 by decide]
      have val : (3 : ZMod 16975143302271505426897585653131126520182328037821729720833840187223)^5658381100757168475632528551043708840060776012607243240277946729074=16551487263227394992493822115803952733554461195694988499168667254598 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_13).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (16975143302271505426897585653131126520182328037821729720833840187223-1)/13=1305780254020885032838275819471625116937102156755517670833372322094 by decide]
      have val : (3 : ZMod 16975143302271505426897585653131126520182328037821729720833840187223)^1305780254020885032838275819471625116937102156755517670833372322094=8989255936473414604622131102248110941624496521437724369788988424279 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1531).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (16975143302271505426897585653131126520182328037821729720833840187223-1)/1531=11087618094233511056105542555931500013182448097858739203679843362 by decide]
      have val : (3 : ZMod 16975143302271505426897585653131126520182328037821729720833840187223)^11087618094233511056105542555931500013182448097858739203679843362=14921563748633452877184157291285796049059835676801410476795648837357 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_173897).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (16975143302271505426897585653131126520182328037821729720833840187223-1)/173897=97616079071355488748498166461360037954549693426693558375554726 by decide]
      have val : (3 : ZMod 16975143302271505426897585653131126520182328037821729720833840187223)^97616079071355488748498166461360037954549693426693558375554726=8974603537500222574104601864001911179636191696158676756791479691939 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1746751).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (16975143302271505426897585653131126520182328037821729720833840187223-1)/1746751=9718124278887778181834494815306318141613961026970489623783722 by decide]
      have val : (3 : ZMod 16975143302271505426897585653131126520182328037821729720833840187223)^9718124278887778181834494815306318141613961026970489623783722=11814250135451560265991647873429968131751834733677848679594938605722 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_12088361983).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (16975143302271505426897585653131126520182328037821729720833840187223-1)/12088361983=1404255045153664424883195992653550447553827859079402430634 by decide]
      have val : (3 : ZMod 16975143302271505426897585653131126520182328037821729720833840187223)^1404255045153664424883195992653550447553827859079402430634=16475144025112416332131040003851009380699632143742564476360573871225 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1392542208042011209).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (16975143302271505426897585653131126520182328037821729720833840187223-1)/1392542208042011209=12190038624494882934654903190361901073074883361958 by decide]
      have val : (3 : ZMod 16975143302271505426897585653131126520182328037821729720833840187223)^12190038624494882934654903190361901073074883361958=4846561848866181928793024044205394442021217702840124476328854578985 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_3088888502468305782559).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (16975143302271505426897585653131126520182328037821729720833840187223-1)/3088888502468305782559=5495550677438439720770191320472561565981793258 by decide]
      have val : (3 : ZMod 16975143302271505426897585653131126520182328037821729720833840187223)^5495550677438439720770191320472561565981793258=6258519060725946566563691764368546796638244837923719006209434858850 := by reduce_mod_char
      rw [val]
      decide

set_option maxRecDepth 15000 in
private theorem prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 : Nat.Prime 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 := by
  refine lucas_primality 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 (3 : ZMod 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737) ?_ (fun p hp hd => ?_)
  · rw [show 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737-1=741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940736 by decide]
    reduce_mod_char
  · have decomp : 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737-1=([2^11, 1129^1, 26813^1, 40644377^1, 17338437577121^1, 16975143302271505426897585653131126520182328037821729720833840187223^1] : List ℕ).prod := by decide
    rw [decomp] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_2).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737-1)/2=370820031313765400762393570950968737029970390548759511952910658072207879752352504046409355846970368 by decide]
      have val : (3 : ZMod 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737)^370820031313765400762393570950968737029970390548759511952910658072207879752352504046409355846970368=741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940736 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_1129).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737-1)/1129=656899966897724359189359735962743555411816458013745813911267773378579060677329502296562189277184 by decide]
      have val : (3 : ZMod 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737)^656899966897724359189359735962743555411816458013745813911267773378579060677329502296562189277184=212262065933750683815115953996057736759512178954046279005894052989396169089385287714388366340823321 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_26813).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737-1)/26813=27659719637024234569976770294332505652479796408366054671458669904315658803740909562257811945472 by decide]
      have val : (3 : ZMod 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737)^27659719637024234569976770294332505652479796408366054671458669904315658803740909562257811945472=701634503197219504631121406021703248833051054119609615061150809847719455528842015987526422627902240 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_40644377).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737-1)/40644377=18247052049230101411685733106499269851274649408392187285976146617880642124363353092921530368 by decide]
      have val : (3 : ZMod 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737)^18247052049230101411685733106499269851274649408392187285976146617880642124363353092921530368=576205876024718772788132307555945264315233631512930008651559801675390760226167793899193841292959458 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_17338437577121).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737-1)/17338437577121=42774330693220288398706358649982409811417398714918678088067505697359502701361803810816 by decide]
      have val : (3 : ZMod 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737)^42774330693220288398706358649982409811417398714918678088067505697359502701361803810816=129353920575489674452884548802353068518275311279663222524722358888287367500942258135297474022303840 := by reduce_mod_char
      rw [val]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime_16975143302271505426897585653131126520182328037821729720833840187223).mp (hp.dvd_of_dvd_pow hpx)
      rw [show (741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737-1)/16975143302271505426897585653131126520182328037821729720833840187223=43689767409992306677793779935232 by decide]
      have val : (3 : ZMod 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737)^43689767409992306677793779935232=264059416234626707409047724092590155375992082268564158330468466363582375279315660706394127416487670 := by reduce_mod_char
      rw [val]
      decide

private theorem avoid_1238926361552897_13793476527666135489124403358859 : Avoid 1238926361552897 13793476527666135489124403358859 := by
  refine .node (by decide) (fun t ht _ hd _ => ?_)
  have h : 13793476527666135489124403358859+1=([2^2, 5^1, 421565335838513^1, 1635983245661111^1] : List ℕ).prod := by decide
  rw [h] at hd
  obtain ⟨w,hw,dw⟩ := (Prime.dvd_prod_iff ht.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · have le := Nat.le_of_dvd (by decide : 0<2) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))
  · have le := Nat.le_of_dvd (by decide : 0<5) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))
  · have le := Nat.le_of_dvd (by decide : 0<421565335838513) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))
  · have le := Nat.le_of_dvd (by decide : 0<1635983245661111) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))

private theorem avoid_1238926361552897_6858383112618019943789085627966716441736433191317 : Avoid 1238926361552897 6858383112618019943789085627966716441736433191317 := by
  refine .node (by decide) (fun t ht _ hd _ => ?_)
  have h : 6858383112618019943789085627966716441736433191317+1=([2^1, 3^1, 151^1, 1899797^1, 288876761^1, 13793476527666135489124403358859^1] : List ℕ).prod := by decide
  rw [h] at hd
  obtain ⟨w,hw,dw⟩ := (Prime.dvd_prod_iff ht.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · have le := Nat.le_of_dvd (by decide : 0<2) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))
  · have le := Nat.le_of_dvd (by decide : 0<3) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))
  · have le := Nat.le_of_dvd (by decide : 0<151) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))
  · have le := Nat.le_of_dvd (by decide : 0<1899797) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))
  · have le := Nat.le_of_dvd (by decide : 0<288876761) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq ht prime_13793476527666135489124403358859).mp (ht.dvd_of_dvd_pow dw)
    exact avoid_1238926361552897_13793476527666135489124403358859

private theorem avoid_1238926361552897_93461639715357977769163558199606896584051237541638188580280321 : Avoid 1238926361552897 93461639715357977769163558199606896584051237541638188580280321 := by
  refine .node (by decide) (fun t ht _ hd _ => ?_)
  have h : 93461639715357977769163558199606896584051237541638188580280321+1=([2^1, 6813678835133^1, 6858383112618019943789085627966716441736433191317^1] : List ℕ).prod := by decide
  rw [h] at hd
  obtain ⟨w,hw,dw⟩ := (Prime.dvd_prod_iff ht.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · have le := Nat.le_of_dvd (by decide : 0<2) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))
  · have le := Nat.le_of_dvd (by decide : 0<6813678835133) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq ht prime_6858383112618019943789085627966716441736433191317).mp (ht.dvd_of_dvd_pow dw)
    exact avoid_1238926361552897_6858383112618019943789085627966716441736433191317

private theorem avoid_59649589127497217_407477800048937789623 : Avoid 59649589127497217 407477800048937789623 := by
  refine .node (by decide) (fun t ht _ hd _ => ?_)
  have h : 407477800048937789623+1=([2^3, 59^1, 71699^1, 12040620145783^1] : List ℕ).prod := by decide
  rw [h] at hd
  obtain ⟨w,hw,dw⟩ := (Prime.dvd_prod_iff ht.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · have le := Nat.le_of_dvd (by decide : 0<2) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))
  · have le := Nat.le_of_dvd (by decide : 0<59) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))
  · have le := Nat.le_of_dvd (by decide : 0<71699) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))
  · have le := Nat.le_of_dvd (by decide : 0<12040620145783) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))

private theorem avoid_59649589127497217_5704689200685129054721 : Avoid 59649589127497217 5704689200685129054721 := by
  refine .node (by decide) (fun t ht _ hd _ => ?_)
  have h : 5704689200685129054721+1=([2^1, 7^1, 407477800048937789623^1] : List ℕ).prod := by decide
  rw [h] at hd
  obtain ⟨w,hw,dw⟩ := (Prime.dvd_prod_iff ht.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · have le := Nat.le_of_dvd (by decide : 0<2) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))
  · have le := Nat.le_of_dvd (by decide : 0<7) (ht.dvd_of_dvd_pow dw)
    exact .small (lt_of_le_of_lt le (by decide))
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq ht prime_407477800048937789623).mp (ht.dvd_of_dvd_pow dw)
    exact avoid_59649589127497217_407477800048937789623

private theorem factors_64 {t : ℕ} (ht:t.Prime) (hd:t∣2^64+1) :
    t=274177 ∨ t=67280421310721 := by
  have h : 2^64+1=([274177, 67280421310721] : List ℕ).prod := by decide
  rw [h] at hd
  obtain ⟨w,hw,dw⟩ := (Prime.dvd_prod_iff ht.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl
  · have := (Nat.prime_dvd_prime_iff_eq ht prime_274177).mp dw
    tauto
  · have := (Nat.prime_dvd_prime_iff_eq ht prime_67280421310721).mp dw
    tauto

theorem exclude_64 {n z p q : ℕ} (zp : z.Prime) (zm : z%24=17) (zd : z∣2^64+1)
    (pm : p∈n.primeFactors.erase 2) (pd : z∣p+1) (lo : 4*z-1≤p) (pq : p≤q)
    (qp : q.Prime) (qm : q%3=1) (qd : q∣2^64+1)
    (path : Relation.ReflTransGen (Edge n) p q) : False := by
  have no := obstruct pm pd lo path
  rcases factors_64 zp zd with rfl|rfl <;>
    rcases factors_64 qp qd with rfl|rfl <;>
    omega

private theorem factors_128 {t : ℕ} (ht:t.Prime) (hd:t∣2^128+1) :
    t=59649589127497217 ∨ t=5704689200685129054721 := by
  have h : 2^128+1=([59649589127497217, 5704689200685129054721] : List ℕ).prod := by decide
  rw [h] at hd
  obtain ⟨w,hw,dw⟩ := (Prime.dvd_prod_iff ht.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl
  · have := (Nat.prime_dvd_prime_iff_eq ht prime_59649589127497217).mp dw
    tauto
  · have := (Nat.prime_dvd_prime_iff_eq ht prime_5704689200685129054721).mp dw
    tauto

theorem exclude_128 {n z p q : ℕ} (zp : z.Prime) (zm : z%24=17) (zd : z∣2^128+1)
    (pm : p∈n.primeFactors.erase 2) (pd : z∣p+1) (lo : 4*z-1≤p) (pq : p≤q)
    (qp : q.Prime) (qm : q%3=1) (qd : q∣2^128+1)
    (path : Relation.ReflTransGen (Edge n) p q) : False := by
  have no := obstruct pm pd lo path
  rcases factors_128 zp zd with rfl|rfl <;>
    rcases factors_128 qp qd with rfl|rfl <;>
    first | omega | exact no avoid_59649589127497217_5704689200685129054721

private theorem factors_256 {t : ℕ} (ht:t.Prime) (hd:t∣2^256+1) :
    t=1238926361552897 ∨ t=93461639715357977769163558199606896584051237541638188580280321 := by
  have h : 2^256+1=([1238926361552897, 93461639715357977769163558199606896584051237541638188580280321] : List ℕ).prod := by decide
  rw [h] at hd
  obtain ⟨w,hw,dw⟩ := (Prime.dvd_prod_iff ht.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl
  · have := (Nat.prime_dvd_prime_iff_eq ht prime_1238926361552897).mp dw
    tauto
  · have := (Nat.prime_dvd_prime_iff_eq ht prime_93461639715357977769163558199606896584051237541638188580280321).mp dw
    tauto

theorem exclude_256 {n z p q : ℕ} (zp : z.Prime) (zm : z%24=17) (zd : z∣2^256+1)
    (pm : p∈n.primeFactors.erase 2) (pd : z∣p+1) (lo : 4*z-1≤p) (pq : p≤q)
    (qp : q.Prime) (qm : q%3=1) (qd : q∣2^256+1)
    (path : Relation.ReflTransGen (Edge n) p q) : False := by
  have no := obstruct pm pd lo path
  rcases factors_256 zp zd with rfl|rfl <;>
    rcases factors_256 qp qd with rfl|rfl <;>
    first | omega | exact no avoid_1238926361552897_93461639715357977769163558199606896584051237541638188580280321

set_option maxRecDepth 15000 in
private theorem factors_512 {t : ℕ} (ht:t.Prime) (hd:t∣2^512+1) :
    t=2424833 ∨ t=7455602825647884208337395736200454918783366342657 ∨ t=741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 := by
  have h : 2^512+1=([2424833, 7455602825647884208337395736200454918783366342657, 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737] : List ℕ).prod := by decide
  rw [h] at hd
  obtain ⟨w,hw,dw⟩ := (Prime.dvd_prod_iff ht.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · have := (Nat.prime_dvd_prime_iff_eq ht prime_2424833).mp dw
    tauto
  · have := (Nat.prime_dvd_prime_iff_eq ht prime_7455602825647884208337395736200454918783366342657).mp dw
    tauto
  · have := (Nat.prime_dvd_prime_iff_eq ht prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737).mp dw
    tauto

theorem exclude_512 {n z p q : ℕ} (zp : z.Prime) (zm : z%24=17) (zd : z∣2^512+1)
    (pm : p∈n.primeFactors.erase 2) (pd : z∣p+1) (lo : 4*z-1≤p) (pq : p≤q)
    (qp : q.Prime) (qm : q%3=1) (qd : q∣2^512+1)
    (path : Relation.ReflTransGen (Edge n) p q) : False := by
  have no := obstruct pm pd lo path
  rcases factors_512 zp zd with rfl|rfl|rfl <;>
    rcases factors_512 qp qd with rfl|rfl|rfl <;>
    omega
end FermatWindow

/-
An admissible exceptional set leaves only small ordinary primes of residue two modulo three.
We use the sparse extension of Graham's argument by @adammcarter in R1.H2.R1.
The normalized balance and its rational estimate below are taken from that author's
`two_adic_le_nine_of_sparse_nonsimple`. The weight at 3 here bounds all possible
continuations of its unique ordinary supplier, including suppliers outside the Fermat seed.
-/
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

namespace FermatSimpleResidue

private theorem no_large_supplier {m K K' q : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧ (K' : ℚ) / K *
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (hq : q ∈ P) (hq59 : 59 ≤ q) (h3 : 3 ∣ q + 1) : False := by
  let β : ℕ → ℚ := fun p => if p = 3 then (4 / 3) * (30 / 29)
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases he : p = 3
    · subst p
      norm_num [β]
    · simpa [β, he] using one_add_le_B (hP p hp).1.two_le
  apply master hP hN hK hKK E hm β hB
  · intro p hp c _ hd _ hchanged
    by_cases he : c = 3
    · subst c
      have hpq := (facts hP hK E).2.2.1 3 (by norm_num) (by norm_num)
        (small_notMem hN (by norm_num)) p hp q hq hd h3
      subst p
      have hq3 : q ≠ 3 := by omega
      have hw : ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ 30 / 29 := by
        calc
          _ ≤ (((59 : ℕ) : ℚ) + 1) / (((59 : ℕ) : ℚ) - 1) :=
            B_anti (by decide : 2 ≤ 59) hq59
          _ = _ := by norm_num
      simp only [β, if_pos rfl, if_neg hq3, Nat.cast_ofNat]
      linarith
    · exact False.elim (hchanged (by simp [β, he]))
  · norm_num [β]
  · norm_num [β]

/-- Every ordinary prime at least 59 is one modulo three. The exceptional set may
contain arbitrary primes, as long as all odd primes outside it are simple. -/
theorem ordinary_mod_three {n q : ℕ} {N : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1)
    (ha : 10 ≤ padicValNat 2 n) (hq : q ∈ n.primeFactors) (hqN : q ∉ N)
    (hq59 : 59 ≤ q) : q % 3 = 1 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hm : 10 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have E := kernel_balance h h2 hs
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p.Prime ∧ p ≠ 2 :=
    fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hMmem : ∀ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
      z.Prime ∧ z ∈ N ∧ 1 ≤ n.factorization z := fun z hz => by
    obtain ⟨h1, hzN⟩ := Finset.mem_filter.mp hz
    have hzpf := Finset.mem_of_mem_erase h1
    exact ⟨Nat.prime_of_mem_primeFactors hzpf, hzN,
      (Nat.prime_of_mem_primeFactors hzpf).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hzpf)⟩
  have hK : ∀ c : ℕ, c.Prime →
      c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z →
      c ∈ N := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hK1 : ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z ≤
      ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z) :=
    Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hNq : ∀ z ∈ N, (N.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast (hN z hz).2.2
  have hK2 : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
        (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) *
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 := by
    have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
      Finset.prod_nonneg fun z hz => by
        have := hNq z hz
        exact div_nonneg (by linarith) (by linarith)
    have hratio : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
          (1 + z ^ n.factorization z) : ℕ) : ℚ) /
        ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) ≤
        ∏ z ∈ N, (1 + 1 / (z : ℚ)) := by
      push_cast
      rw [← Finset.prod_div_distrib]
      refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
        (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
          (fun z _ => by positivity)
          (fun z _ _ => by
            have : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
            linarith))
      · positivity
      · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
        have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
        have hpow : (z : ℚ) ≤ (z : ℚ) ^ n.factorization z := by
          calc (z : ℚ) = (z : ℚ) ^ 1 := (pow_one _).symm
            _ ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
        have hzpos : (0 : ℚ) < z := by linarith
        rw [div_le_iff₀ (by linarith)]
        have : 1 / (z : ℚ) * (z : ℚ) ^ n.factorization z ≥ 1 := by
          rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hzpos]
          linarith
        nlinarith
    calc _ ≤ (∏ z ∈ N, (1 + 1 / (z : ℚ))) * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
          mul_le_mul_of_nonneg_right hratio hΛ0
      _ = ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z hz => ?_
          have := hNq z hz
          have hzpos : (z : ℚ) ≠ 0 := by linarith
          have hden : (z : ℚ) - 2 - (N.card : ℚ) ≠ 0 := by linarith
          field_simp
      _ ≤ 2101 / 2097 := hΛ
  have hq0 : ¬ 3 ∣ q := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3)
      (Nat.prime_of_mem_primeFactors hq)).mp hd
    omega
  by_contra hc
  have hq' : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, hq⟩, hqN⟩
  apply no_large_supplier hP hN hK ⟨hK1, hK2⟩ E hm hq' hq59
  omega

/-- Combine the ordinary residue with the dyadic divisibility of a Fermat divisor. -/
theorem twelve_dvd {k q : ℕ} (hq : q % 3 = 1) (hd : 4 * 2 ^ k ∣ q - 1) :
    12 * 2 ^ k ∣ q - 1 := by
  have hc : Nat.Coprime 3 (4 * 2 ^ k) :=
    (by decide : Nat.Coprime 3 4).mul_right ((by decide : Nat.Coprime 3 2).pow_right k)
  have h3 : 3 ∣ q - 1 := by omega
  have hprod := hc.mul_dvd_of_dvd_of_dvd h3 hd
  simpa only [← Nat.mul_assoc] using hprod

end FermatSimpleResidue

namespace FermatWindow

private theorem candidates {a : ℕ} (ge : 64≤a) (lt : a<1024)
    (pure : ordCompl[2] a=1) : a=64 ∨ a=128 ∨ a=256 ∨ a=512 := by
  have he := LTS1052S4E.power_two_exponent pure
  have lo : 6≤a.factorization 2 := by
    by_contra! h
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show a.factorization 2≤5 by omega)
    rw [←he] at le
    omega
  have hi : a.factorization 2≤9 := by
    by_contra! h
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show 10≤a.factorization 2 by omega)
    rw [←he] at le
    omega
  generalize hk : a.factorization 2=k at he lo hi
  interval_cases k <;> norm_num at he <;> omega

theorem bounded_window {n a z p q : ℕ} (ge : 64≤a) (pure : ordCompl[2] a=1)
    (zp : z.Prime) (zr : z%24=17) (zd : z∣2^a+1) (pm : p∈n.primeFactors.erase 2)
    (pd : z∣p+1) (lo : 4*z-1≤p) (pq : p≤q) (qp : q.Prime) (qr : q%3=1)
    (qd : q∣2^a+1) (path : Relation.ReflTransGen (FermatReverse.Edge n) p q) : 1024≤a := by
  by_contra! small
  rcases candidates ge small pure with rfl|rfl|rfl|rfl
  · exact exclude_64 zp zr zd pm pd lo pq qp qr qd path
  · exact exclude_128 zp zr zd pm pd lo pq qp qr qd path
  · exact exclude_256 zp zr zd pm pd lo pq qp qr qd path
  · exact exclude_512 zp zr zd pm pd lo pq qp qr qd path
end FermatWindow

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1_H1_R2.H1 := by
  dsimp only [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1_H1_R2.H1]
  intro n hn S hS hmin prod ge pure
  have outside : ∀ r∈n.primeFactors, r≠2 → r∉S → n.factorization r=1 := by
    intro r rm nr no
    have rp := Nat.prime_of_mem_primeFactors rm
    have pos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rm)
    have bound : ¬2≤n.factorization r := fun e => no ((hS r).2
      ⟨rp,nr,(rp.pow_dvd_iff_le_factorization hn.2.ne').2 e⟩)
    omega
  have regular : ∀ t∈n.primeFactors.erase 2, n.factorization t=1 → 59≤t → t%3=1 := by
    intro t tm te tg
    have tp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase tm)
    have nt : t∉S := fun ts => by
      have e := (tp.pow_dvd_iff_le_factorization hn.2.ne').1 ((hS t).1 ts).2.2
      omega
    exact FermatSimpleResidue.ordinary_mod_three hn
      (fun s sm => ⟨((hS s).1 sm).1,hmin s sm⟩) prod outside (by omega)
      (Finset.mem_of_mem_erase tm) nt tg
  refine ⟨regular,?_⟩
  intro z p q zp zr zd pm pd lo pq qm qe qd q4 path
  have zm : 17≤z := by omega
  have qr := regular q qm qe (by omega)
  have qp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase qm)
  refine ⟨FermatWindow.bounded_window ge pure zp zr zd pm pd lo pq qp qr qd path,?_⟩
  have h := LTS1052S4E.power_two_exponent pure
  have hd : 4*2^(padicValNat 2 n).factorization 2∣q-1 := by rwa [←h]
  have d := FermatSimpleResidue.twelve_dvd qr hd
  rwa [←h] at d
