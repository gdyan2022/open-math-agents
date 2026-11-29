import ExactFermatCarrier
import CommonSupplierRows

/-! Prime divisors of the entire binary source in the two-repeated-prime
branch of Erdős 1052. For binary exponent a = 2^k t with t odd and k at
least seven, the thin ten-prime window forces every prime divisor of
2^a+1 below ten billion to be 167772161, to occur to exponent one, and
to have k = 23. The finite window checks 794 candidates and traces
the nine survivors through a second generation of prime divisors.
Additional lemmas describe the parity and size of ordinary suppliers.
For example 163577857 divides 2^(13*2^20)+1 but does not divide
the Fermat number at index twenty. Its double generation of divisors
thus matters for the full binary source. For residue-two factors of
the initial Fermat number alone stronger arithmetic bounds already
appear in upstream #60876 and in @ubuwaits' Fermat-base tables.
The same window applies to the larger repeated prime's shifted power
when its exponent is divisible by 2^21. The odd half of that shift
is squarefree, coprime to its exponent and to every other shift, and
has no prime divisor below ten billion.
The uniform bound on a remains open. Build the two sibling imports
using the upstream project's Lean environment. -/

/- An ordinary odd prime in the thin ten-prime window cannot be one
modulo 2^22 below ten billion on the two-repeat branch. The two-prime
condition is used: two of the nine surviving first-level candidates
would each force two distinct primes to equal the smaller repeat. -/
namespace FermatBinaryRootWindow
open Finset FermatBand7933 FermatActualExterior FermatOddSources
private def Bad (q:ℕ) := q.Prime ∧ q≠2 ∧ q<25000 ∧ (q∉core ∨ q∈blocked)
private instance (q:ℕ) : Decidable (Bad q) := by unfold Bad; infer_instance
private def tablePrimes : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,47,59,67,71,73,79,89,113,179,191,193,199,281,353,449,509,761,3083,3209,5323,6793,12011,19433,22037}
private theorem tablePrimes_sound (q:ℕ) (h:q∈tablePrimes) : Bad q := by
  simp only [tablePrimes,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact ⟨by norm_num1,by decide,by decide,by decide⟩
private def largeRows : Finset ℕ := {138412033,163577857,754974721,918552577,1572864001,2025848833,3749707777,5347737601,9474932737}
private def value (i:ℕ) := 1+12582912*(i+1)
private def witnesses : List (List ℕ) := [
  [7,5,13,61,1187,401,5,7,5,11,0,5,0,229,7,13,5,31,307,83,11,5,53,3313,109,10337,5,1109,7,7,4229,5],
  [449,1051,67,7,5,23,7309,12253,137,5,7,17,797,12227,5,1093,31,7,7823,5,11,11,13,29,5,41,89,0,17,5,15139,7],
  [11,97,5,13,19483,67,7,5,0,19,11,11,5,7,43,31,13,5,191,23,7,28057,5,17,719,1181,1061,5,19,13,17,443],
  [5,11,7,643,37,5,83,26237,17,7,5,281,11,157,31,5,7,29,227,151,5,89,509,7,433,5,1447,1609,0,61,5,79],
  [17,23,11,5,13,7,967,13,5,37,103,41,7,5,29,5,311,13,5,7,37579,19,3607,5,11,1709,7,47,5,167,13,31],
  [0,5,17,11,43,191,5,23,7,251,47,5,31,347,11,7,5,137,283,17,41,5,7,73,13,11,5,19,2543,7,7,5],
  [1877,6793,101,48091,5,13,23,59,29,5,47,7,22037,199,5,11,5,14419,7,5,199,17,761,281,5,7,11,3209,113,5,59,13],
  [7,19,5,29,18587,11,17,5,239,419,31,67,5,509,7,163,11,5,109,4021,19,7,5,17,37,13,43,5,7,47743,12011,79],
  [5,4231,29,7,5167,5,11,19,17,31,5,23,83,503,179,5,11,7,71,13,5,193,5,113,7,5,19,1579,11,37,5,7],
  [13,30697,23,5,3083,43,7,11,5,0,17,11633,3659,5,67,41,13,13591,5,107,7,6863,2029,5,37,23,13,7,5,11,5,241],
  [19,5,7,5,149,89,5,13,11,7,20107,5,17,1523,379,1303,5,7,353,11,13,5,17,7,41,29,5,10141,6841,17,7,5],
  [9929,13,131,331,5,7,19,23,2557,5,179,487,7,491,5,73,5,61,5323,5,11,5309,29,223,5,19,7,13,12101,5,23,11],
  [89,7,5,6793,281,31,47,5,7,53,11,211,5,601,5,7,17,5,73,29,199,11,5,53527,571,22037,17,5,14387,7,89,19],
  [5,17,13,607,7,5,43,157,0,63587,5,7,23,46919,61,5,29,37,7,59,5,47,11,3209,12703,5,7,79,13,1039,5,103],
  [7,11,69163,5,2711,19,683,7,5,13,5,11,11,5,7,5,191,43,5,41,17,7,13,5,19,149,23,73,5,7,11027,13567],
  [139,5,11,7,47,17,5,71,3089,19,7,5,11,11,59,883,5,7,587,53,233,5,17,67,7,113,5,37,41,13,19,5],
  [7,31,409,11,5,83,7,17,23,5,13,5,709,7,5,2179,127,19,941,5,7,5,701,13,5,11,443,7,7,5,647,23],
  [31,269,5,439,11,41,97,5,53,7,641,193,5,463,71,11,7,5,31,5,50989,163,5,7,151,109,11,5,4649,12689,7,31],
  [5,29,47,3463,157,5,263,5,19,2647,5,13,7,23,41,5,11,5,43,7,5,7687,101,22619,13,5,7,11,17,19,5,1019],
  [67061,7,197,5,23,13,11,1381,5,7,37,139,71,5,149,7,19,11,5,509,107,71,7,5,307,5,5557,23,5,7,17,13],
  [47,5,68909,19,7,3299,5,11,5,173,8039,5,13,103,19433,17,5,11,7,7,19,5,19,193,29,7,5,521,31,11,457,5],
  [7,5,61,18211,5,353,13,7,11,5,55207,83,41479,1279,5,16747,5,17,479,5,37,7,73,25939,5,1153,56951,31,7,5,11,5],
  [13,18371,5,7,5,3329,239,5,94049,11,7,7,5,13,67477,19,739,5,29,17,11,137,5,23,7,37,13,5,4933,233,349,7],
  [5,157,19,997,17,5,7,13,97,7121,5,131,2131,7,23,5,0,10099,41,19,5,11,139,79,16811,5,71,7,53,42773,5,73],
  [11,13,7,5,503,23,17,1559,5,7,1033,11,29,5,13,5,7,7,5,109,88169,59,11,5,31,2503]]
private def Check (b:ℕ) : Bool := (List.range 32).all fun j=>
  let p:=value (32*b+j)
  let d:=((witnesses[b]?).getD [])[j]?.getD 0
  decide (794≤32*b+j ∨ p∈largeRows ∨ (1<d ∧ d<p ∧ d∣p) ∨ (d∈tablePrimes ∧ d∣p+1))
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block0 : Check 0=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block1 : Check 1=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block2 : Check 2=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block3 : Check 3=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block4 : Check 4=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block5 : Check 5=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block6 : Check 6=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block7 : Check 7=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block8 : Check 8=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block9 : Check 9=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block10 : Check 10=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block11 : Check 11=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block12 : Check 12=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block13 : Check 13=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block14 : Check 14=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block15 : Check 15=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block16 : Check 16=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block17 : Check 17=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block18 : Check 18=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block19 : Check 19=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block20 : Check 20=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block21 : Check 21=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block22 : Check 22=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block23 : Check 23=true := by decide +kernel
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem block24 : Check 24=true := by decide +kernel

private theorem blocks (b:Fin 25) : Check b.val=true := by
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

set_option maxHeartbeats 600000 in
private theorem row {p:ℕ} (pr:p.Prime) (lo:p<10000000000) (r:p%3=1) (ord:4194304∣p-1) :
    p∈largeRows ∨ ∃d:ℕ,Bad d ∧ d∣p+1 := by
  obtain ⟨v,hv⟩ := ord
  have pos := pr.one_lt
  have vr : (4194304*v)%3=0 := by rw [←hv]; omega
  rw [Nat.mul_mod,show 4194304%3=1 by decide,one_mul,Nat.mod_mod] at vr
  obtain ⟨w,hw⟩ := Nat.dvd_of_mod_eq_zero vr
  have wp : 0<w := by omega
  let i:=w-1
  have wi : i+1=w := Nat.sub_add_cancel wp
  have eq : p=value i := by
    change p=1+12582912*(i+1)
    rw [wi]
    rw [hw] at hv
    omega
  have cap : i<794 := by dsimp [value] at eq; omega
  let b : Fin 25 := ⟨i/32,by omega⟩
  let j : Fin 32 := ⟨i%32,Nat.mod_lt _ (by decide)⟩
  have ind : 32*b.val+j.val=i := by dsimp only [b,j]; omega
  have h := List.all_eq_true.mp (show (List.range 32).all _=true from blocks b) j.val (List.mem_range.mpr j.isLt)
  dsimp only at h
  replace h := of_decide_eq_true h
  rw [ind,←eq] at h
  rcases h with out|ex|⟨h1,h2,dv⟩|⟨bd,dv⟩
  · omega
  · exact Or.inl ex
  · rcases (Nat.dvd_prime pr).mp dv with e|e <;> omega
  · exact Or.inr ⟨_,tablePrimes_sound _ bd,dv⟩

private theorem simple {n p:ℕ} {S:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (spec:∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (mem:p∈ordinary n S) : n.factorization p=1 := by
  obtain ⟨pr,np⟩ := prime mem
  have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp mem).1))
  by_contra! ne
  exact (mem_filter.mp mem).2 ((spec p).mpr ⟨pr,np,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

private theorem prime69206017 : Nat.Prime 69206017 := by
  apply FermatCarrier66.prime_certificate 69206017 5 [(2,21,69206016),(3,1,62565269),(11,1,50277537)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime81788929 : Nat.Prime 81788929 := by
  apply FermatCarrier66.prime_certificate 81788929 7 [(2,21,81788928),(3,1,53259935),(13,1,21883133)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime377487361 : Nat.Prime 377487361 := by
  apply FermatCarrier66.prime_certificate 377487361 7 [(2,23,377487360),(3,2,247215227),(5,1,210312251)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime459276289 : Nat.Prime 459276289 := by
  apply FermatCarrier66.prime_certificate 459276289 11 [(2,21,459276288),(3,1,152617330),(73,1,108968734)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime786432001 : Nat.Prime 786432001 := by
  apply FermatCarrier66.prime_certificate 786432001 7 [(2,21,786432000),(3,1,460160258),(5,3,440950447)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime1012924417 : Nat.Prime 1012924417 := by
  apply FermatCarrier66.prime_certificate 1012924417 5 [(2,21,1012924416),(3,1,376372134),(7,1,733985845),(23,1,917981362)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime2673868801 : Nat.Prime 2673868801 := by
  apply FermatCarrier66.prime_certificate 2673868801 22 [(2,21,2673868800),(3,1,1307145226),(5,2,2033141809),(17,1,1534507328)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem second {p y:ℕ} (ex:p∈largeRows) (small:y<2080000)
    (forced:∀q d:ℕ,q.Prime → q%3=1 → 19423<q → q∣p+1 → Bad d → d∣q+1 → q=y) : False := by
  simp only [largeRows,mem_insert,mem_singleton] at ex
  rcases ex with h|h|h|h|h|h|h|h|h
  · subst p
    have h0 := forced 69206017 7 prime69206017 (by decide) (by decide) (by decide) ⟨by norm_num1,by decide,by decide,by decide⟩ (by decide)
    omega
  · subst p
    have h0 := forced 81788929 5 prime81788929 (by decide) (by decide) (by decide) ⟨by norm_num1,by decide,by decide,by decide⟩ (by decide)
    omega
  · subst p
    have h0 := forced 377487361 7 prime377487361 (by decide) (by decide) (by decide) ⟨by norm_num1,by decide,by decide,by decide⟩ (by decide)
    omega
  · subst p
    have h0 := forced 459276289 5 prime459276289 (by decide) (by decide) (by decide) ⟨by norm_num1,by decide,by decide,by decide⟩ (by decide)
    omega
  · subst p
    have h0 := forced 786432001 17 prime786432001 (by decide) (by decide) (by decide) ⟨by norm_num1,by decide,by decide,by decide⟩ (by decide)
    omega
  · subst p
    have h0 := forced 1012924417 11 prime1012924417 (by decide) (by decide) (by decide) ⟨by norm_num1,by decide,by decide,by decide⟩ (by decide)
    omega
  · subst p
    have h0 := forced 37579 5 (by norm_num1) (by decide) (by decide) (by decide) ⟨by norm_num1,by decide,by decide,by decide⟩ (by decide)
    have h1 := forced 49891 12473 (by norm_num1) (by decide) (by decide) (by decide) ⟨by norm_num1,by decide,by decide,by decide⟩ (by decide)
    omega
  · subst p
    have h0 := forced 2673868801 11 prime2673868801 (by decide) (by decide) (by decide) ⟨by norm_num1,by decide,by decide,by decide⟩ (by decide)
    omega
  · subst p
    have h0 := forced 66067 83 (by norm_num1) (by decide) (by decide) (by decide) ⟨by norm_num1,by decide,by decide,by decide⟩ (by decide)
    have h1 := forced 71707 7 (by norm_num1) (by decide) (by decide) (by decide) ⟨by norm_num1,by decide,by decide,by decide⟩ (by decide)
    omega

theorem floor {n p y z:ℕ} {S:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (spec:∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (pair:S={y,z}) (big:∀q∈S,25000≤q)
    (small:y<2080000) (zr:z%3=2) (base:core⊆ordinary n S)
    (gap:∀q∈ordinary n S,q<49468 → q∈core)
    (pm:p∈ordinary n S) (pr:p%3=1) (ord:4194304∣p-1) : 10000000000≤p := by
  have pf {u:ℕ} (m:u∈ordinary n S) := mem_of_mem_erase (mem_filter.mp m).1
  have eq {u:ℕ} (m:u∈ordinary n S) : shift n u=u+1 := by rw [shift,simple hn spec m,pow_one,add_comm]
  have ban {v q:ℕ} (vm:v∈ordinary n S) (high:19423<v) (bad:Bad q) (dv:q∣v+1) : False := by
    obtain ⟨qp,q2,low,cond⟩ := bad
    have qm := member hn (pf vm) qp q2 (eq vm ▸ dv)
    have away : q∉S := fun h=>(not_le_of_gt low) (big q h)
    have qo : q∈ordinary n S := mem_filter.mpr ⟨qm,away⟩
    have inCore := gap q qo (by omega)
    rcases cond with no|used
    · exact no inCore
    · have slots : ∀r∈blocked,∃s∈core,r∣s+1 := by decide +kernel
      obtain ⟨s,sm,sd⟩ := slots q used
      have other := base sm
      have same := unique hn qp q2 (simple hn spec qo) (pf vm) (pf other) (eq vm ▸ dv) (eq other ▸ sd)
      have sh := (by decide : ∀r∈core,r≤19423) s sm
      omega
  by_contra! cap
  have p1 := (prime pm).1.one_lt
  have large := Nat.le_of_dvd (by omega : 0<p-1) ord
  rcases row (prime pm).1 cap pr ord with listed|⟨d,bd,dv⟩
  · apply second listed small
    intro q d qp qr high dv bad dd
    have q2 : q≠2 := by omega
    have qm := member hn (pf pm) qp q2 (eq pm ▸ dv)
    have rep : q∈S := by
      by_contra away
      exact ban (mem_filter.mpr ⟨qm,away⟩) high bad dd
    rw [pair,mem_insert,mem_singleton] at rep
    exact rep.resolve_right (by omega)
  · exact ban pm (by omega) bd dv
end FermatBinaryRootWindow

/- The ten-billion exclusion holds for every prime divisor of the
entire binary source, even when the odd index multiplier exceeds one. -/
namespace FermatWholeRoot7933
open Finset FermatBand7933 FermatActualExterior

theorem whole {n y z k t:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (two:2∣n) (five:5∣n) (nineteen:19∣n) (two23:223∣n)
    (spec:∀p,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (lower:25000≤y) (small:y<2080000) (lt:y<z)
    (low:7≤k) (odd:Odd t) (eq:n.factorization 2=2^k*t)
    (known:∀p∈core,p∣n)
    (gap:∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) :
    let a:=n.factorization 2
    20≤k ∧ a.Coprime (2^a+1) ∧ Odd (padicValNat z (2^a+1)) ∧
    ∀p:ℕ,p.Prime → p∣2^a+1 → p<10000000000 →
      k=23 ∧ p=z ∧ z=167772161 ∧ padicValNat z (2^a+1)=1 := by
  obtain ⟨i20,ex,_,zr,_,co,pa,value,prof⟩ :=
    FermatExactCarrier.structure_of_window hn two five nineteen two23 spec lower small lt low odd eq gap
  have big (q:ℕ) (mq:q∈({y,z}:Finset ℕ)) : 25000≤q := by
    simp only [mem_insert,mem_singleton] at mq
    rcases mq with e|e <;> omega
  obtain ⟨base,win,_⟩ := FermatTwoEven7933.ordinary_data hn spec big known gap
  refine ⟨i20,co,pa,?_⟩
  intro p pp pd cap
  have ps := prof p pp pd
  have pz : p=z := by
    by_contra other
    obtain ⟨r,one⟩ := ps.2.2 other
    have p2 : p≠2 := by have := ps.2.1; omega
    have pm : p∈ordinary n {y,z} := mem_filter.mpr ⟨mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr
      ⟨pp,Nat.dvd_of_factorization_pos (by rw [one]; decide),hn.2.ne'⟩⟩,by
        simp only [mem_insert,mem_singleton,not_or]; exact ⟨by have := ps.2.1; omega,other⟩⟩
    have dp : 4194304∣p-1 := (Nat.pow_dvd_pow 2 (show 22≤k+2 by omega)).trans ps.1
    exact (not_le_of_gt cap) (FermatBinaryRootWindow.floor hn spec rfl big small zr base win pm r dp)
  subst p
  obtain ⟨ks,zz⟩ := ex.resolve_right (not_le_of_gt cap)
  exact ⟨ks,rfl,zz,value.trans (by rw [ks,zz]; exact FermatCarrierValue23.single)⟩

end FermatWholeRoot7933

/- Apply the ordinary-prime window to arbitrary shifted prime powers.
At high dyadic order every small odd factor of any such component
would have to be the larger repeat. It cannot divide its own shift. -/
namespace FermatRepeatedShiftWindow
open Finset FermatOddSources FermatActualExterior FermatBand7933

theorem either_large {n y z u p:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (spec:∀p,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (lt:y<z) (yl:25000≤y) (ys:y<2080000) (zr:z%3=2)
    (known:∀p∈core,p∣n)
    (gap:∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core)
    (um:u∈n.primeFactors) (ed:2^21∣n.factorization u) (pp:p.Prime) (p2:p≠2)
    (dv:p∣shift n u) : p=z ∨ 10000000000≤p := by
  by_cases other:p=z
  · exact Or.inl other
  right
  have order := FermatSquarefreeRow7933.dyadic pp p2 ed dv
  change 4194304∣p-1 at order
  have high := Nat.le_of_dvd (show 0<p-1 by have := pp.one_lt; omega) order
  have pm : p∈ordinary n {y,z} := mem_filter.mpr ⟨member hn um pp p2 dv,by
    simp only [mem_insert,mem_singleton,not_or]; exact ⟨by omega,other⟩⟩
  have floor (q:ℕ) (mem:q∈({y,z}:Finset ℕ)) : 25000≤q := by
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with e|e <;> omega
  obtain ⟨base,win,reg⟩ := FermatTwoEven7933.ordinary_data hn spec floor known gap
  exact FermatBinaryRootWindow.floor hn spec rfl floor ys zr base win pm (reg p pm (by omega)) order

theorem large_shift {n y z:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (spec:∀p,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (lt:y<z) (yl:25000≤y) (ys:y<2080000) (zr:z%3=2)
    (known:∀p∈core,p∣n)
    (gap:∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core)
    (ed:2^21∣n.factorization z) :
    let T:=shift n z/2
    Odd T ∧ Squarefree T ∧ (n.factorization z).Coprime T ∧
    (∀p∈T.primeFactors,10000000000≤p) ∧
    (∀v∈n.primeFactors,v≠z → T.Coprime (shift n v)) := by
  let T:=shift n z/2
  obtain ⟨zp,z2,sq⟩ := (spec z).mp (by simp)
  have zd := (dvd_pow_self z (by decide : 2≠0)).trans sq
  have zm := Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩
  have en := zp.factorization_pos_of_dvd hn.2.ne' zd
  have even := even_iff_two_dvd.mpr ((by decide : 2∣2^21).trans ed)
  obtain ⟨j,ej⟩ := even
  have zo := Nat.odd_iff.mp (zp.odd_of_ne_two z2)
  have z4 : z%4=1 ∨ z%4=3 := by omega
  have mod : z^2%4=1 := by rw [Nat.pow_mod]; rcases z4 with h|h <;> rw [h]
  have m4 : z^n.factorization z%4=1 := by
    rw [ej,←two_mul,pow_mul,Nat.pow_mod,mod,one_pow]; decide
  have odd : Odd T := by apply Nat.odd_iff.mpr; dsimp only [T,shift]; omega
  have split : shift n z=2*T := by dsimp only [T,shift]; omega
  have td : T∣shift n z := split ▸ dvd_mul_left T 2
  have all (p:ℕ) (mp:p∈T.primeFactors) : 10000000000≤p ∧ p∈ordinary n {y,z} := by
    have pp := Nat.prime_of_mem_primeFactors mp
    have dp := Nat.dvd_of_mem_primeFactors mp
    have p2 : p≠2 := by rintro rfl; exact odd.not_two_dvd_nat dp
    have dv := dp.trans td
    have away : p≠z := by
      intro eq
      subst p
      exact zp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self z (by omega : n.factorization z≠0))).mp dv)
    have lower := (either_large hn spec lt yl ys zr known gap zm ed pp p2 dv).resolve_left away
    exact ⟨lower,mem_filter.mpr ⟨member hn zm pp p2 dv,by
      simp only [mem_insert,mem_singleton,not_or]; exact ⟨by omega,away⟩⟩⟩
  have free : Squarefree T := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp sqp
    have dp := (dvd_mul_right p p).trans sqp
    have pm := (all p (Nat.mem_primeFactors.mpr ⟨pp,dp,odd.pos.ne'⟩)).2
    have big := (sqp.trans td).trans (dvd_prod_of_mem (shift n) zm)
    rw [total hn,←pow_two] at big
    have p2 := (prime pm).2
    have co := ((Nat.coprime_primes pp Nat.prime_two).mpr p2).pow_left 2
    exact (mem_filter.mp pm).2 ((spec p).mpr ⟨pp,p2,co.dvd_of_dvd_mul_left big⟩)
  exact ⟨odd,free,FermatK4LayerCoprime.coprime (b:=z) (T:=T) odd free (by simpa only [shift,add_comm 1] using split),
    fun p mp=>(all p mp).1,FermatRowExclusive7933.exclusive hn spec zm odd.pos.ne' td (fun p mp=>(all p mp).2)⟩
end FermatRepeatedShiftWindow
