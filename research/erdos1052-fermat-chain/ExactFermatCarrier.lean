import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-! Locate the only small Fermat carrier for the two-repeated-prime
branch of Erdős 1052. At index seven or higher the thin window forces
the index to be at least twenty. Below ten billion a Fermat prime
divisor at these indices must be 167772161, and its index must be 23.
The binary exponent is coprime to its power of two plus one; the
valuation of the carrier is odd and unchanged from the Fermat component.
The uniform upper bound on the binary exponent is open.

The Fermat factor at index 23 is classical (Pervushin, 1878; see the
FermatSearch factor table). The new finite check certifies exclusion
of every other prime below ten billion at all indices at least twenty.
The upstream arguments used here are #42691, #43509, #50854 and #52513.
-/

/- On the two-repeated-prime branch, the larger prime carries the exact Fermat
component at a prime at least 66,000,000. The index exclusions and residue
lifting are due to @jaredsaintaubin (#50854). The binary Lucas verification
uses the trace proof adapted from @intellicoins1 (5f5f1871cf). The factors at
indices 7, 8 and 10 occur in the classical Fermat factor tables. At 10 the
second large prime would supply 5 a second time after 19. -/
namespace FermatCarrier66

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2 (prime_59649589127497217)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1.Fermat

lemma square_trace (a m : ℕ) (xs : List Bool) (u v : ℕ)
    (init : (a:ZMod m)^u=(v:ZMod m)) :
    let z := xs.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat, (z.2*z.2*(if b then a else 1))%m)) (u,v)
    (a:ZMod m)^z.1=(z.2:ZMod m) := by
  induction xs generalizing u v with
  | nil => exact init
  | cons b xs ih =>
    apply ih
    cases b <;> simp [pow_add,pow_mul,pow_two,init]

lemma eval_power {a m e v : ℕ}
    (cert : e.bits.reverse.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat, (z.2*z.2*(if b then a else 1))%m)) (0,1) = (e,v)) :
    (a:ZMod m)^e=(v:ZMod m) := by
  have h := square_trace a m e.bits.reverse 0 1 (by simp)
  simpa only [cert] using h


lemma prime_certificate (n a : ℕ) (L : List (ℕ×ℕ×ℕ))
    (prod : (L.map (fun c => c.1^c.2.1)).prod=n-1)
    (ps : ∀ c∈L,c.1.Prime) :
    let run := fun e : ℕ => e.bits.reverse.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat,(z.2*z.2*(if b then a else 1))%n)) (0,1)
    run (n-1)=(n-1,1) → (∀ c∈L, run ((n-1)/c.1)=((n-1)/c.1,c.2.2) ∧
      c.2.2%n≠1%n) → n.Prime := by
  dsimp only
  intro full every
  apply lucas_primality n (a:ZMod n) (by simpa only [Nat.cast_one] using eval_power full)
  intro q hq hd
  rw [←prod] at hd
  obtain ⟨y,hy,hdy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hy
  subst y
  have eq := (Nat.prime_dvd_prime_iff_eq hq (ps c hc)).mp (hq.dvd_of_dvd_pow hdy)
  subst q
  obtain ⟨trace,diff⟩ := every c hc
  rw [eval_power trace]
  intro eq
  apply diff
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using eq)
private theorem prime_3853149761 : Nat.Prime 3853149761 := by
  apply prime_certificate 3853149761 6 [(2,6,3853149760),(5,1,2694843562),(719,1,803003822),(16747,1,3140195378)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply prime_certificate 1238926361552897 3 [(2,11,1238926361552896),(157,1,196133765836405),(3853149761,1,437771075092802)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · exact prime_3853149761

private theorem prime_45592577 : Nat.Prime 45592577 := by
  apply prime_certificate 45592577 3 [(2,12,45592576),(11131,1,6181419)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl
  · norm_num1
  · norm_num1

private theorem prime_6487031809 : Nat.Prime 6487031809 := by
  apply prime_certificate 6487031809 7 [(2,14,6487031808),(3,2,370700344),(29,1,1706837087),(37,1,2803872759),(41,1,2843121849)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private def sq (k p : ℕ) : ℕ := ((fun x : ℕ => x*x%p)^[k] (2%p))

private def clearBlock (k scale start count : ℕ) : Bool :=
  (List.range count).all (fun i =>
    let p := 1+scale*(start+i)
    sq k p != p-1)

private theorem blockSound {k scale start count j : ℕ} (ok : clearBlock k scale start count=true)
    (lo : start≤j) (hi : j<start+count) : sq k (1+scale*j) ≠ (1+scale*j)-1 := by
  have ix : j-start ∈ List.range count := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp ok (j-start) ix
  simpa [show start+(j-start)=j by omega] using h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b14_1 : clearBlock 14 65536 1 192=true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b14_193 : clearBlock 14 65536 193 192=true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b14_385 : clearBlock 14 65536 385 192=true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b14_577 : clearBlock 14 65536 577 192=true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b14_769 : clearBlock 14 65536 769 192=true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b14_961 : clearBlock 14 65536 961 47=true := by decide +kernel

private theorem cover14 (j : ℕ) (lo : 0<j) (hi : j<1008) :
    sq 14 (1+65536*j) ≠ (1+65536*j)-1 := by
  by_cases part1 : j<193
  · exact blockSound b14_1 (by omega) (by omega)
  by_cases part193 : j<385
  · exact blockSound b14_193 (by omega) (by omega)
  by_cases part385 : j<577
  · exact blockSound b14_385 (by omega) (by omega)
  by_cases part577 : j<769
  · exact blockSound b14_577 (by omega) (by omega)
  by_cases part769 : j<961
  · exact blockSound b14_769 (by omega) (by omega)
  exact blockSound b14_961 (by omega) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b16_1 : clearBlock 16 262144 1 192=true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b16_193 : clearBlock 16 262144 193 59=true := by decide +kernel

private theorem cover16 (j : ℕ) (lo : 0<j) (hi : j<252) :
    sq 16 (1+262144*j) ≠ (1+262144*j)-1 := by
  by_cases part1 : j<193
  · exact blockSound b16_1 (by omega) (by omega)
  exact blockSound b16_193 (by omega) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b17_1 : clearBlock 17 524288 1 125=true := by decide +kernel

private theorem cover17 (j : ℕ) (lo : 0<j) (hi : j<126) :
    sq 17 (1+524288*j) ≠ (1+524288*j)-1 := by
  exact blockSound b17_1 (by omega) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b20_1 : clearBlock 20 4194304 1 15=true := by decide +kernel

private theorem cover20 (j : ℕ) (lo : 0<j) (hi : j<16) :
    sq 20 (1+4194304*j) ≠ (1+4194304*j)-1 := by
  exact blockSound b20_1 (by omega) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b21_1 : clearBlock 21 8388608 1 7=true := by decide +kernel

private theorem cover21 (j : ℕ) (lo : 0<j) (hi : j<8) :
    sq 21 (1+8388608*j) ≠ (1+8388608*j)-1 := by
  exact blockSound b21_1 (by omega) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b22_1 : clearBlock 22 16777216 1 3=true := by decide +kernel

private theorem cover22 (j : ℕ) (lo : 0<j) (hi : j<4) :
    sq 22 (1+16777216*j) ≠ (1+16777216*j)-1 := by
  exact blockSound b22_1 (by omega) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem b23_1 : clearBlock 23 33554432 1 1=true := by decide +kernel

private theorem cover23 (j : ℕ) (lo : 0<j) (hi : j<2) :
    sq 23 (1+33554432*j) ≠ (1+33554432*j)-1 := by
  exact blockSound b23_1 (by omega) (by omega)

/-- Only these seven remaining indices require a finite computation. The seven
row lengths are 1007, 251, 125, 15, 7, 3, and 1. All integer multiples are
tested, including composite candidate divisors. -/
theorem large_factor {p k : ℕ} (pr : p.Prime) (dv : p∣Nat.fermatNumber k) (lo : 7≤k)
    (known : k≠7 ∧ k≠8 ∧ k≠10)
    (absent : k∉([9,11,12,13,15,18,19,25,30,36,77,284]:List ℕ)) : 66000000≤p := by
  by_contra! cap
  have pos := pr.one_lt
  obtain ⟨j,hj⟩ := Nat.fermat_primeFactors_one_lt k p (by omega) pr dv
  have eq : p=1+2^(k+2)*j := by simpa only [Nat.add_comm,Nat.mul_comm] using hj
  have jp : 0<j := by
    by_contra! no
    have zj : j=0 := by omega
    simp [zj] at eq
    omega
  have ly : 2^(k+2)≤p-1 := Nat.le_of_dvd (by omega) ⟨j,by omega⟩
  have high : k≤23 := by
    by_contra! bad
    have big : (2:ℕ)^26≤2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at big
    omega
  have d := Nat.mod_eq_zero_of_dvd dv
  change ((2:ℕ)^2^k+1)%p=0 at d
  rw [Nat.add_mod,Nat.mod_eq_of_lt pos] at d
  have md := Nat.mod_lt ((2:ℕ)^2^k) (by omega : 0<p)
  have e : (2:ℕ)^2^k%p+1=p := by
    by_contra no
    have lt : (2:ℕ)^2^k%p+1<p := by omega
    rw [Nat.mod_eq_of_lt lt] at d
    omega
  have hit : sq k p=p-1 := by rw [sq,sqResidue_correct]; omega
  clear hj md d e dv pr ly
  simp only [List.mem_cons,List.not_mem_nil,or_false] at absent
  have cases : k=14 ∨ k=16 ∨ k=17 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at eq
    rw [eq] at hit
    exact cover14 j jp (by omega) hit
  · norm_num at eq
    rw [eq] at hit
    exact cover16 j jp (by omega) hit
  · norm_num at eq
    rw [eq] at hit
    exact cover17 j jp (by omega) hit
  · norm_num at eq
    rw [eq] at hit
    exact cover20 j jp (by omega) hit
  · norm_num at eq
    rw [eq] at hit
    exact cover21 j jp (by omega) hit
  · norm_num at eq
    rw [eq] at hit
    exact cover22 j jp (by omega) hit
  · norm_num at eq
    rw [eq] at hit
    exact cover23 j jp (by omega) hit

private theorem fermat_residue {k : ℕ} (low : 1≤k) : Nat.fermatNumber k%3=2 := by
  obtain ⟨i,hi⟩ : ∃i,k=i+1 := ⟨k-1,by omega⟩
  have pow : (2:ℕ)^(2^k)%3=1 := by rw [hi,pow_succ',pow_mul,Nat.pow_mod]; norm_num
  unfold Nat.fermatNumber
  omega

private theorem at_least_two {e : ℕ} (pos : 0<e) (no : e%(2*1)≠1) : 2≤e := by omega

set_option maxHeartbeats 600000 in
/-- The two primes in the hypotheses are precisely the repeated odd primes.
The strict bound on the smaller prime is supplied by #52513. -/
theorem carrier {n k u y z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (five : 5∣n) (nineteen : 19∣n)
    (s3 : ¬3^2∣n) (s5 : ¬5^2∣n) (s19 : ¬19^2∣n)
    (spec : ∀p,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (small : y<2080000) (lt : y<z) (lo : 7≤k) (odd : Odd u)
    (eq : n.factorization 2=2^k*u) :
    66000000≤z ∧ z∣Nat.fermatNumber k ∧ z%3=2 ∧ Even (n.factorization z) := by
  have eqz (p : ℕ) (big : 2080000≤p) (mem : p∈({y,z}:Finset ℕ)) : p=z := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    omega
  have repeated (p : ℕ) (pr : p.Prime) (dv : p∣Nat.fermatNumber k) (res : p%3=2) :
      p∈({y,z}:Finset ℕ) ∧ Even (n.factorization p) := by
    obtain ⟨v,vp,vd,_,v2,vs,ve⟩ := residueDivisor hn two five s3 s5 (by omega : 2≤k) odd eq dv res
    obtain rfl := (Nat.prime_dvd_prime_iff_eq vp pr).mp vd
    exact ⟨(spec _).mpr ⟨vp,v2,vs⟩,ve⟩
  have finish (p : ℕ) (pr : p.Prime) (big : 66000000≤p) (dv : p∣Nat.fermatNumber k)
      (res : p%3=2) : 66000000≤z ∧ z∣Nat.fermatNumber k ∧ z%3=2 ∧ Even (n.factorization z) := by
    obtain ⟨m,e⟩ := repeated p pr dv res
    have same := eqz p (by omega) m
    simpa only [←same] using (show 66000000≤p ∧ p∣Nat.fermatNumber k ∧ p%3=2 ∧ Even (n.factorization p) from ⟨big,dv,res,e⟩)
  by_cases seven : k=7
  · subst k
    exact finish 59649589127497217 prime_59649589127497217 (by decide)
      (by apply dvdOfResidue (by decide); decide) (by decide)
  by_cases eight : k=8
  · subst k
    exact finish 1238926361552897 prime_1238926361552897 (by decide)
      (by apply dvdOfResidue (by decide); decide) (by decide)
  by_cases ten : k=10
  · subst k
    have f : 45592577∣Nat.fermatNumber 10 := by apply dvdOfResidue (by decide); decide
    have g : 6487031809∣Nat.fermatNumber 10 := by apply dvdOfResidue (by decide); decide
    have fst := eqz 45592577 (by decide) (repeated 45592577 prime_45592577 f (by decide)).1
    have seed : Nat.fermatNumber 10 ∣ 2^n.factorization 2+1 := by
      have d := odd.nat_add_dvd_pow_add_pow ((2:ℕ)^(2^10)) 1
      rw [one_pow,←pow_mul,←eq] at d
      exact d
    have pn : 6487031809∣n := component_divisor hn Nat.prime_two two (by decide) (g.trans seed)
    have no := no_second_source (p:=6487031809) (d:=1) (r:=19) (s:=5) hn prime_6487031809 pn
      (by decide) (by decide) nineteen s19 (by decide) (by decide) s5 (by decide)
    have pos := prime_6487031809.factorization_pos_of_dvd hn.2.ne' pn
    have sq : 6487031809^2∣n :=
      (prime_6487031809.pow_dvd_iff_le_factorization hn.2.ne').mpr (at_least_two pos no)
    have snd := eqz 6487031809 (by decide) ((spec _).mpr ⟨prime_6487031809,by decide,sq⟩)
    exact False.elim ((by decide : (45592577:ℕ)≠6487031809) (fst.trans snd.symm))
  by_cases blocked : k∈([9,11,12,13,15,18,19,25,30,36,77,284]:List ℕ)
  · have h := twelveIndicesRequireThree hn two five s3 s5 spec odd eq blocked
    have card : ({y,z}:Finset ℕ).card=2 := by simp [lt.ne]
    omega
  obtain ⟨p,pp,pd,res,_,_,_⟩ := residueDivisor hn two five s3 s5 (by omega : 2≤k) odd eq
    (dvd_refl (Nat.fermatNumber k)) (fermat_residue (by omega))
  exact finish p pp (large_factor pp pd lo ⟨seven,eight,ten⟩ blocked) pd res
end FermatCarrier66

/- The two repeated odd primes must occur at a Fermat index at least twenty.
The underlying individual factor chains are the ones used by @sepivip
for the singleton branch (#42691, note #195115, commit 78e2c3f2fa).
The related #43509 allows a second repeated prime fixed at 3967.
Here each large intermediate is separated from the second repeated prime by
the small-prime bound. Two intermediates are separated from the Fermat
carrier by their orders modulo its required power of two. The other seven
indices use @jaredsaintaubin's repeated-prime count, #50854. -/
namespace FermatCarrierTwenty
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3
  (prime_5704689200685129054721 prime_93461639715357977769163558199606896584051237541638188580280321
   prime_6813678835133 prime_6487031809 prime_116928085873074369829035993834596371340386703423373313
   prime_9661881871 prime_603867617 prime_825753601 prime_31065037602817 fermat_dvd_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1.Fermat
  (component_divisor no_second_source dvdOfResidue twelveIndicesRequireThree)

private theorem exactly_one {e : ℕ} (pos : 0<e) (hi : ¬2≤e) : e=1 := by omega

set_option maxRecDepth 2000 in
set_option maxHeartbeats 600000 in
/-- The congruence, residue and the small bound on the first prime suffice.
Only the two explicit forbidden divisors 67 and 113 are needed from the
ordinary-prime window. -/
theorem index {n y z k m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (five : 5∣n) (nineteen : 19∣n) (two23 : 223∣n)
    (spec : ∀p,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ylow : 25000≤y) (ylimit : y<2080000) (lt : y<z)
    (res : z%3=2) (cong : 2^(k+2)∣z-1) (lo : 7≤k)
    (odd : Odd m) (eq : n.factorization 2=2^k*m)
    (no67 : ¬67∣n) (no113 : ¬113∣n) : 20≤k := by
  have smallSq (p : ℕ) (pr : p.Prime) (p2 : p≠2) (low : p<25000) : ¬p^2∣n := by
    intro sq
    have mem := (spec p).mpr ⟨pr,p2,sq⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    omega
  have simple (p : ℕ) (pr : p.Prime) (high : 2080000≤p)
      (apart : p%3=1 ∨ ¬2^(k+2)∣p-1) (pn : p∣n) : n.factorization p=1 := by
    apply exactly_one (pr.factorization_pos_of_dvd hn.2.ne' pn)
    intro sq
    have mem := (spec p).mpr ⟨pr,by omega,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr sq⟩
    rcases Finset.mem_insert.mp mem with same|other
    · omega
    have same := Finset.mem_singleton.mp other
    subst p
    exact apart.elim (fun h=>by omega) (fun h=>h cong)
  have fn : Nat.fermatNumber k∣n := component_divisor hn Nat.prime_two two
    (Nat.coprime_two_right.mpr (Nat.odd_fermatNumber k)) (fermat_dvd_seed eq odd)
  have seed (p : ℕ) (pr : p.Prime) (high : 2080000≤p) (residue : p%3=1)
      (dv : p∣Nat.fermatNumber k) : p∣n ∧ n.factorization p=1 :=
    ⟨dv.trans fn,simple p pr high (Or.inl residue) (dv.trans fn)⟩
  have next (p q : ℕ) (pr : p.Prime) (ordinary : p∣n ∧ n.factorization p=1)
      (cop : q.Coprime 2) (dv : q∣p+1) : q∣n :=
    component_divisor hn pr ordinary.1 cop (by simpa only [ordinary.2,pow_one] using dv)
  have clash (p r s : ℕ) (pr : p.Prime) (ordinary : p∣n ∧ n.factorization p=1)
      (ne : p≠r) (rp : r.Prime) (rn : r∣n) (rs : ¬r^2∣n)
      (cop : (s^2).Coprime 2) (sr : s∣1+r) (ss : ¬s^2∣n) (sp : s∣p+1) : False := by
    have bad := no_second_source (d:=1) hn pr ordinary.1 ne rp rn rs cop sr ss
      (by simpa only [pow_one] using sp)
    exact bad (by rw [ordinary.2])
  have spentThree (p : ℕ) (pr : p.Prime) (ordinary : p∣n ∧ n.factorization p=1)
      (ne : p≠5) (dv : 3∣p+1) : False := clash p 5 3 pr ordinary ne (by decide) five
    (smallSq 5 (by decide) (by decide) (by decide)) (by decide) (by decide)
    (smallSq 3 (by decide) (by decide) (by decide)) dv
  have forbidden : k∉([9,11,12,13,15,18,19,25,30,36,77,284]:List ℕ) := by
    intro mem
    have count := twelveIndicesRequireThree hn two five
      (smallSq 3 (by decide) (by decide) (by decide))
      (smallSq 5 (by decide) (by decide) (by decide)) spec odd eq mem
    have card : ({y,z}:Finset ℕ).card=2 := by simp [lt.ne]
    omega
  by_contra! bound
  simp only [List.mem_cons,List.not_mem_nil,or_false] at forbidden
  have cases : k=7 ∨ k=8 ∨ k=10 ∨ k=14 ∨ k=16 ∨ k=17 := by omega
  clear forbidden
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · have h := seed 5704689200685129054721 prime_5704689200685129054721 (by decide) (by decide)
      (by apply dvdOfResidue (by decide); decide)
    exact clash _ 223 7 prime_5704689200685129054721 h (by decide) (by norm_num1) two23
      (smallSq 223 (by norm_num1) (by decide) (by decide)) (by decide) (by decide)
      (smallSq 7 (by decide) (by decide) (by decide)) (by decide)
  · have h := seed 93461639715357977769163558199606896584051237541638188580280321 prime_93461639715357977769163558199606896584051237541638188580280321 (by decide) (by decide)
      (by apply dvdOfResidue (by decide); decide)
    have v := next _ 6813678835133 prime_93461639715357977769163558199606896584051237541638188580280321 h (by decide) (by decide)
    have e := simple 6813678835133 prime_6813678835133 (by decide) (Or.inr (by decide)) v
    exact spentThree _ prime_6813678835133 ⟨v,e⟩ (by decide) (by decide)
  · have h := seed 6487031809 prime_6487031809 (by decide) (by decide)
      (by apply dvdOfResidue (by decide); decide)
    exact clash _ 19 5 prime_6487031809 h (by decide) (by decide) nineteen
      (smallSq 19 (by decide) (by decide) (by decide)) (by decide) (by decide)
      (smallSq 5 (by decide) (by decide) (by decide)) (by decide)
  · have h := seed 116928085873074369829035993834596371340386703423373313 prime_116928085873074369829035993834596371340386703423373313 (by decide) (by decide)
      (by apply dvdOfResidue (by decide); decide)
    have v := next _ 9661881871 prime_116928085873074369829035993834596371340386703423373313 h (by decide) (by decide)
    have e := simple 9661881871 prime_9661881871 (by decide) (Or.inl (by decide)) v
    have w := next _ 603867617 prime_9661881871 ⟨v,e⟩ (by decide) (by decide)
    have f := simple 603867617 prime_603867617 (by decide) (Or.inr (by decide)) w
    exact spentThree _ prime_603867617 ⟨w,f⟩ (by decide) (by decide)
  · have h := seed 825753601 prime_825753601 (by decide) (by decide)
      (by apply dvdOfResidue (by decide); decide)
    exact no113 (next _ 113 prime_825753601 h (by decide) (by decide))
  · have h := seed 31065037602817 prime_31065037602817 (by decide) (by decide)
      (by apply dvdOfResidue (by decide); decide)
    exact no67 (next _ 67 prime_31065037602817 h (by decide) (by decide))

/-- Discharge the two exclusions from the ordinary divisors below 49468. -/
theorem index_of_window {n y z k m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (five : 5∣n) (nineteen : 19∣n) (two23 : 223∣n)
    (spec : ∀p,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ylow : 25000≤y) (ylimit : y<2080000) (lt : y<z)
    (res : z%3=2) (cong : 2^(k+2)∣z-1) (lo : 7≤k)
    (odd : Odd m) (eq : n.factorization 2=2^k*m)
    (gap : ∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 →
      p∈({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ)) : 20≤k := by
  have absent (p : ℕ) (pp : p.Prime) (p2 : p≠2) (low : p<25000)
      (off : p∉({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ)) : ¬p∣n := by
    intro pn
    have sq : ¬p^2∣n := by
      intro square
      have mem := (spec p).mpr ⟨pp,p2,square⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      omega
    exact off (gap p pp p2 pn sq (by omega))
  exact index hn two five nineteen two23 spec ylow ylimit lt res cong lo odd eq
    (absent 67 (by decide) (by decide) (by decide) (by decide))
    (absent 113 (by decide) (by decide) (by decide) (by decide))
end FermatCarrierTwenty

/- If k is at least 20, there is just one prime divisor of any Fermat
number F_k below ten billion: 167772161 at index 23. Every candidate
is 1 modulo 4194304. Repeated squaring 34 times checks all 2384
multipliers; one additional hit corresponds to the composite F_5.
The modular squaring identity is from #50854. -/
namespace FermatTenBillion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1.Fermat

private def value (j : ℕ) := 1+4194304*j
private def residue (p : ℕ) := (fun x : ℕ=>x*x%p)^[34] (2%p)
private def Check (b : ℕ) : Prop := ∀i:Fin 32,
  let j:=1+32*b+i.val
  j≤2384 → residue (value j)=1 → j=40 ∨ j=1024
private instance (b : ℕ) : Decidable (Check b) := by unfold Check; infer_instance

private theorem block0 : Check 0 := by decide +kernel
private theorem block1 : Check 1 := by decide +kernel
private theorem block2 : Check 2 := by decide +kernel
private theorem block3 : Check 3 := by decide +kernel
private theorem block4 : Check 4 := by decide +kernel
private theorem block5 : Check 5 := by decide +kernel
private theorem block6 : Check 6 := by decide +kernel
private theorem block7 : Check 7 := by decide +kernel
private theorem block8 : Check 8 := by decide +kernel
private theorem block9 : Check 9 := by decide +kernel
private theorem block10 : Check 10 := by decide +kernel
private theorem block11 : Check 11 := by decide +kernel
private theorem block12 : Check 12 := by decide +kernel
private theorem block13 : Check 13 := by decide +kernel
private theorem block14 : Check 14 := by decide +kernel
private theorem block15 : Check 15 := by decide +kernel
private theorem block16 : Check 16 := by decide +kernel
private theorem block17 : Check 17 := by decide +kernel
private theorem block18 : Check 18 := by decide +kernel
private theorem block19 : Check 19 := by decide +kernel
private theorem block20 : Check 20 := by decide +kernel
private theorem block21 : Check 21 := by decide +kernel
private theorem block22 : Check 22 := by decide +kernel
private theorem block23 : Check 23 := by decide +kernel
private theorem block24 : Check 24 := by decide +kernel
private theorem block25 : Check 25 := by decide +kernel
private theorem block26 : Check 26 := by decide +kernel
private theorem block27 : Check 27 := by decide +kernel
private theorem block28 : Check 28 := by decide +kernel
private theorem block29 : Check 29 := by decide +kernel
private theorem block30 : Check 30 := by decide +kernel
private theorem block31 : Check 31 := by decide +kernel
private theorem block32 : Check 32 := by decide +kernel
private theorem block33 : Check 33 := by decide +kernel
private theorem block34 : Check 34 := by decide +kernel
private theorem block35 : Check 35 := by decide +kernel
private theorem block36 : Check 36 := by decide +kernel
private theorem block37 : Check 37 := by decide +kernel
private theorem block38 : Check 38 := by decide +kernel
private theorem block39 : Check 39 := by decide +kernel
private theorem block40 : Check 40 := by decide +kernel
private theorem block41 : Check 41 := by decide +kernel
private theorem block42 : Check 42 := by decide +kernel
private theorem block43 : Check 43 := by decide +kernel
private theorem block44 : Check 44 := by decide +kernel
private theorem block45 : Check 45 := by decide +kernel
private theorem block46 : Check 46 := by decide +kernel
private theorem block47 : Check 47 := by decide +kernel
private theorem block48 : Check 48 := by decide +kernel
private theorem block49 : Check 49 := by decide +kernel
private theorem block50 : Check 50 := by decide +kernel
private theorem block51 : Check 51 := by decide +kernel
private theorem block52 : Check 52 := by decide +kernel
private theorem block53 : Check 53 := by decide +kernel
private theorem block54 : Check 54 := by decide +kernel
private theorem block55 : Check 55 := by decide +kernel
private theorem block56 : Check 56 := by decide +kernel
private theorem block57 : Check 57 := by decide +kernel
private theorem block58 : Check 58 := by decide +kernel
private theorem block59 : Check 59 := by decide +kernel
private theorem block60 : Check 60 := by decide +kernel
private theorem block61 : Check 61 := by decide +kernel
private theorem block62 : Check 62 := by decide +kernel
private theorem block63 : Check 63 := by decide +kernel
private theorem block64 : Check 64 := by decide +kernel
private theorem block65 : Check 65 := by decide +kernel
private theorem block66 : Check 66 := by decide +kernel
private theorem block67 : Check 67 := by decide +kernel
private theorem block68 : Check 68 := by decide +kernel
private theorem block69 : Check 69 := by decide +kernel
private theorem block70 : Check 70 := by decide +kernel
private theorem block71 : Check 71 := by decide +kernel
private theorem block72 : Check 72 := by decide +kernel
private theorem block73 : Check 73 := by decide +kernel
private theorem block74 : Check 74 := by decide +kernel

private theorem blocks (b : Fin 75) : Check b.val := by
  fin_cases b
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
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68
  · exact block69
  · exact block70
  · exact block71
  · exact block72
  · exact block73
  · exact block74

private theorem table {j : ℕ} (jp : 0<j) (cap : j≤2384) (hit : residue (value j)=1) : j=40 ∨ j=1024 := by
  let b : Fin 75 := ⟨(j-1)/32,by omega⟩
  let i : Fin 32 := ⟨(j-1)%32,Nat.mod_lt _ (by decide)⟩
  have eq : 1+32*b.val+i.val=j := by dsimp [b,i]; omega
  have ok := blocks b i
  rw [eq] at ok
  exact ok cap hit

theorem hit_at_23 : 167772161∣Nat.fermatNumber 23 :=
  dvdOfResidue (by decide) (by decide +kernel)

theorem classify {k p : ℕ} (lo : 20≤k) (pr : p.Prime) (dv : p∣Nat.fermatNumber k) :
    (k=23 ∧ p=167772161) ∨ 10000000000≤p := by
  by_cases high : 10000000000≤p
  · exact Or.inr high
  left
  have pos := pr.one_lt
  obtain ⟨u,hu⟩ := Nat.fermat_primeFactors_one_lt k p (by omega) pr dv
  have eq : p=1+2^(k+2)*u := by simpa only [Nat.add_comm,Nat.mul_comm] using hu
  have d : 2^(k+2)∣p-1 := ⟨u,by omega⟩
  have step : 4194304∣p-1 := (Nat.pow_dvd_pow 2 (show 22≤k+2 by omega)).trans d
  obtain ⟨j,hj⟩ := step
  have pe : p=value j := by dsimp [value]; omega
  have jp : 0<j := by omega
  have jc : j≤2384 := by omega
  have powbound := Nat.le_of_dvd (by omega : 0<p-1) d
  have k34 : k+1≤34 := by
    by_contra! bad
    have hi := Nat.pow_le_pow_right (by decide : 0<2) (show 34≤k+2 by omega)
    norm_num at hi
    omega
  have w := (ZMod.natCast_eq_zero_iff (Nat.fermatNumber k) p).mpr dv
  change (((2:ℕ)^(2^k)+1:ℕ):ZMod p)=0 at w
  push_cast at w
  have neg : (2:ZMod p)^(2^k) = -1 := by linear_combination w
  have per : (2:ZMod p)^(2^(k+1))=1 := by rw [pow_succ (2:ℕ) k,pow_mul,neg]; norm_num
  obtain ⟨v,hv⟩ := Nat.pow_dvd_pow 2 k34
  have one : (2:ZMod p)^(2^34)=1 := by rw [hv,pow_mul,per,one_pow]
  have cast : (((2:ℕ)^(2^34):ℕ):ZMod p)=(1:ℕ) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using one
  have rem := (ZMod.natCast_eq_natCast_iff' ((2:ℕ)^(2^34)) 1 p).mp cast
  have hit : residue p=1 := by
    unfold residue
    rw [sqResidue_correct]
    simpa only [Nat.mod_eq_of_lt pos] using rem
  rcases table jp jc (pe ▸ hit) with a|a
  · have ep : p=167772161 := by rw [pe,a]; decide
    refine ⟨?_,ep⟩
    by_contra ne
    have cop := Nat.coprime_fermatNumber_fermatNumber ne
    have h := Nat.dvd_gcd dv (show p∣Nat.fermatNumber 23 from ep ▸ hit_at_23)
    rw [cop.gcd_eq_one] at h
    exact pr.not_dvd_one h
  · have ep : p=4294967297 := by rw [pe,a]; decide
    have f : 641∣p := ep ▸ (by decide : 641∣4294967297)
    rcases (Nat.dvd_prime pr).mp f with h|h <;> omega

end FermatTenBillion

/- The small carrier at index 23 has valuation exactly one. The Lucas
certificate uses the classical generator 3 as in the upstream
Erdos1052 three-power branch; the square modulus is checked by 23
modular squarings. -/
namespace FermatCarrierValue23
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1.Fermat

theorem prime : Nat.Prime 167772161 := by
  refine lucas_primality 167772161 (3 : ZMod 167772161) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 167772161 - 1 = [2^25, 5^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst h
    reduce_mod_char
    decide

private theorem residue {k p : ℕ} (h :
    (((fun x:ℕ=>x*x%(p^2))^[k] (2%(p^2)))+1)%(p^2)≠0) : ¬p^2∣Nat.fermatNumber k := by
  intro dvd
  apply h
  rw [sqResidue_correct,Nat.mod_add_mod]
  exact Nat.mod_eq_zero_of_dvd dvd

private theorem nonzeroF (k:ℕ) : Nat.fermatNumber k≠0 := Nat.succ_ne_zero ((2:ℕ)^(2^k))
private theorem value_of_bounds {e:ℕ} (p:0<e) (q:¬2≤e) : e=1 := by omega

theorem single : padicValNat 167772161 (Nat.fermatNumber 23)=1 := by
  have ne := nonzeroF 23
  have one := prime.factorization_pos_of_dvd ne FermatTenBillion.hit_at_23
  have no : ¬167772161^2∣Nat.fermatNumber 23 := residue (by decide +kernel)
  have hi := mt (prime.pow_dvd_iff_le_factorization ne).mpr no
  exact (Nat.factorization_def _ prime).symm.trans (value_of_bounds one hi)
end FermatCarrierValue23

/- A high-index Fermat carrier for the two-repeated-prime branch of Erdős
1052. The combined theorem needs only the thin ten-prime window, the known
small-prime bound, and an index at least seven. The whole-source argument
adapts the coprimality proof of @jaredsaintaubin (#52513). The small-index
chains use @sepivip (#42691 and #43509) and the count from #50854. -/
namespace FermatExactCarrier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 (component_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 (component_divisor no_second_source)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.Arithmetic

set_option maxHeartbeats 550000 in
private theorem whole {n y z k t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (n2 : 2∣n) (n5 : 5∣n)
    (s3 : ¬3^2∣n) (s5 : ¬5^2∣n)
    (pair : ∀p,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (small : y<2080000) (low : 20≤k) (odd : Odd t) (eq : n.factorization 2=2^k*t) :
    (2^n.factorization 2+1)∣n ∧
    ∀p : ℕ,p.Prime → p∣2^n.factorization 2+1 → 2^(k+2)∣p-1 ∧ 4194305≤p ∧
       (p≠z → p%3=1 ∧ n.factorization p=1) := by
  have tpos : 0<t := by obtain ⟨u,hu⟩ := odd; omega
  have apos : 0<n.factorization 2 := eq ▸ Nat.mul_pos (Nat.two_pow_pos k) tpos
  have oddRoot : Odd (2^n.factorization 2+1) := (even_two.pow_of_ne_zero apos.ne').add_one
  have root : 2^n.factorization 2+1∣n :=
    component_divisor hn Nat.prime_two n2 (Nat.coprime_two_right.mpr oddRoot) (dvd_refl _)
  refine ⟨root,?_⟩
  intro p pr dv
  have p2 : p≠2 := fun h=>oddRoot.not_two_dvd_nat (h ▸ dv)
  have cg := rootCongruence pr p2 (by omega : 2≤k) (by simpa only [eq] using dv)
  have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt pr.one_lt) cg
  have minimum : (2:ℕ)^22≤2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at minimum
  have lo : 4194305≤p := by omega
  refine ⟨cg,lo,?_⟩
  intro other
  have noSquare : ¬p^2∣n := by
    intro sq
    rcases Finset.mem_insert.mp ((pair p).mpr ⟨pr,p2,sq⟩) with h|h
    · omega
    · exact other (Finset.mem_singleton.mp h)
  have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have pn := dv.trans root
  have pos := pr.factorization_pos_of_dvd n0 pn
  have upper := mt (pr.pow_dvd_iff_le_factorization n0).mpr noSquare
  have one : n.factorization p=1 := by omega
  refine ⟨?_,one⟩
  have notTwo : p%3≠2 := by
    intro res
    have blocked := no_second_source (d:=1) (s:=3) (r:=5) hn pr pn (by omega)
      (by norm_num) n5 s5 (by decide) (by decide) s3
      (by simpa only [pow_one] using (show 3∣p+1 by omega))
    exact blocked (by rw [one])
  have notZero : p%3≠0 := by
    intro zero
    have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero zero)
    omega
  omega

set_option maxHeartbeats 550000 in
private theorem coprime {n y z k t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (n2 : 2∣n) (n5 : 5∣n)
    (s3 : ¬3^2∣n) (s5 : ¬5^2∣n)
    (pair : ∀p,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (zf : z∣Nat.fermatNumber k) (zr : z%3=2)
    (small : y<2080000) (low : 20≤k) (odd : Odd t) (eq : n.factorization 2=2^k*t) :
    (n.factorization 2).Coprime (2^n.factorization 2+1) ∧
    Odd (padicValNat z (2^n.factorization 2+1)) ∧
    padicValNat z (2^n.factorization 2+1)=padicValNat z (Nat.fermatNumber k) := by
  have ⟨root,all⟩ := whole hn n2 n5 s3 s5 pair small low odd eq
  have ⟨zp,z2,_⟩ := (pair z).mp (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let x := (2:ℕ)^(2^k)
  have xr : x%3=1 := by
    obtain ⟨i,hi⟩ : ∃i,k=i+1 := ⟨k-1,by omega⟩
    dsimp [x]
    rw [hi,pow_succ',pow_mul,Nat.pow_mod]
    norm_num
  have rex : (2:ℕ)^n.factorization 2=x^t := by rw [eq,pow_mul]
  have only (p : ℕ) (pr : p.Prime) (dv : p∣x^t+1) (res : p%3=2) : p=z := by
    by_contra ne
    obtain ⟨_,_,different⟩ := all p pr (by rwa [rex])
    have := (different ne).1
    omega
  obtain ⟨nt,parity,same⟩ := noIndexCarrier zp z2 zr xr zf odd only
  refine ⟨?_,by simpa only [rex] using parity,by simpa only [rex,Nat.fermatNumber,x] using same⟩
  apply Nat.coprime_of_dvd
  intro p pr pa pd
  have prof := all p pr pd
  by_cases same : p=z
  · subst p
    rw [eq] at pa
    rcases zp.dvd_mul.mp pa with dy|dt
    · exact z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp (zp.dvd_of_dvd_pow dy))
    · exact nt dt
  · have lo := prof.2.1
    have sq := sharedExponentSquare pr (Nat.odd_iff.mpr (pr.eq_two_or_odd.resolve_left (by omega))) pa pd
    have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
    have v := (pr.pow_dvd_iff_le_factorization n0).mp (sq.trans root)
    have one := (prof.2.2 same).2
    omega

/-- The major factor and the entire binary source at all eligible indices. -/
theorem structure_of_window {n y z k t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (five : 5∣n) (nineteen : 19∣n) (two23 : 223∣n)
    (spec : ∀p,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (lower : 25000≤y) (small : y<2080000) (lt : y<z)
    (low : 7≤k) (odd : Odd t) (eq : n.factorization 2=2^k*t)
    (gap : ∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 →
      p∈({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ)) :
    20≤k ∧ ((k=23 ∧ z=167772161) ∨ 10000000000≤z) ∧
    z∣Nat.fermatNumber k ∧ z%3=2 ∧ Even (n.factorization z) ∧
    (n.factorization 2).Coprime (2^n.factorization 2+1) ∧
    Odd (padicValNat z (2^n.factorization 2+1)) ∧
    padicValNat z (2^n.factorization 2+1)=padicValNat z (Nat.fermatNumber k) ∧
    ∀p:ℕ,p.Prime → p∣2^n.factorization 2+1 → 2^(k+2)∣p-1 ∧ 4194305≤p ∧
       (p≠z → p%3=1 ∧ n.factorization p=1) := by
  have nsq (p:ℕ) (pr:p.Prime) (p2:p≠2) (lo:p<25000) : ¬p^2∣n := by
    intro sq
    have mem := (spec p).mpr ⟨pr,p2,sq⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    omega
  have s3 := nsq 3 Nat.prime_three (by decide) (by decide)
  have s5 := nsq 5 (by norm_num) (by decide) (by decide)
  have s19 := nsq 19 (by norm_num) (by decide) (by decide)
  obtain ⟨_,zf,zr,ze⟩ := FermatCarrier66.carrier hn two five nineteen s3 s5 s19 spec small lt low odd eq
  have zp := ((spec z).mp (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  obtain ⟨u,hu⟩ := Nat.fermat_primeFactors_one_lt k z (by omega) zp zf
  have form : z=1+2^(k+2)*u := by simpa only [Nat.add_comm,Nat.mul_comm] using hu
  have cong : 2^(k+2)∣z-1 := ⟨u,by omega⟩
  have i20 := FermatCarrierTwenty.index_of_window hn two five nineteen two23 spec lower small lt zr cong low odd eq gap
  obtain ⟨co,par,val⟩ := coprime hn two five s3 s5 spec zf zr small i20 odd eq
  exact ⟨i20,FermatTenBillion.classify i20 zp zf,zf,zr,ze,co,par,val,(whole hn two five s3 s5 spec small i20 odd eq).2⟩

/-- Apply this to the checked all-rank reciprocal-mass bound in BoundedRepeated7933. -/
theorem partner_of_mass {y z : ℕ} (h : (1/1000000:ℚ)<1/(y:ℚ)+1/(z:ℚ))
    (zlo : 167772161≤z) : y≤1005996 := by
  by_contra! no
  have Y : (1:ℚ)/y≤1/1005997 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt no)
  have Z : (1:ℚ)/z≤1/167772161 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast zlo)
  linarith only [h,Y,Z]

end FermatExactCarrier

namespace FermatExactCarrier

/-- For the exceptional small carrier the full binary source has valuation one. -/
theorem small_value {a z k:ℕ}
    (cases : (k=23 ∧ z=167772161) ∨ 10000000000≤z)
    (small : z<10000000000)
    (val : padicValNat z (2^a+1)=padicValNat z (Nat.fermatNumber k)) :
    k=23 ∧ z=167772161 ∧ padicValNat z (2^a+1)=1 := by
  obtain ⟨rfl,rfl⟩ := cases.resolve_right (Nat.not_le_of_gt small)
  exact ⟨rfl,rfl,val.trans FermatCarrierValue23.single⟩

end FermatExactCarrier
