import BinaryMultiplierExtension
import BinaryWieferichWindow

/-! A prime multiplier in the first possible failure of binary squarefreeness
must divide y-1. This makes the remaining finite comparison small. -/
namespace FermatExceptionalIndex
open FermatK4MultiplierWindow

theorem index_dvd {y u:ℕ} (yp:y.Prime) (up:u.Prime) (lo:40423≤y) (ne:y≠65537)
    (div:y∣2^(16*u)+1) : u∣y-1 := by
  let _ : Fact y.Prime:=⟨yp⟩
  have nz:(2:ZMod y)≠0:=by
    intro eq
    have dv:y∣2:=(ZMod.natCast_eq_zero_iff 2 y).mp eq
    have := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  let g:=orderOf (2:ZMod y)
  have gy:g∣y-1:=ZMod.orderOf_dvd_card_sub_one nz
  have gx:(2:ZMod y)^(16*u) = -1:=by
    have zero:(((2^(16*u)+1:ℕ):ZMod y))=0:=(ZMod.natCast_eq_zero_iff _ _).mpr div
    push_cast at zero
    exact eq_neg_of_add_eq_zero_left zero
  have gt:g∣32*u:=by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 32*u=16*u*2 by omega,pow_mul,gx]
    norm_num
  have uf:u∣y-1:=by
    by_contra no
    have co:g.Coprime u:=(up.coprime_iff_not_dvd.mpr (fun hit=>no (hit.trans gy))).symm
    have g32:g∣32:=co.dvd_of_dvd_mul_right gt
    have eq:(2:ZMod y)^32=1:=orderOf_dvd_iff_pow_eq_one.mp g32
    have z:((4294967295:ℕ):ZMod y)=0:=by
      have rewrite : ((4294967295:ℕ):ZMod y)+1=(2:ZMod y)^32 := by norm_num
      rw [eq] at rewrite
      simpa using rewrite
    have d:y∣4294967295:=(ZMod.natCast_eq_zero_iff _ _).mp z
    rw [show (4294967295:ℕ)=3*5*17*257*65537 by decide] at d
    simp only [yp.dvd_mul] at d
    have small {p:ℕ} (dv:y∣p) (hp:0<p) (lt:p<40423) : False:=by have:=Nat.le_of_dvd hp dv; omega
    rcases d with (((d|d)|d)|d)|d
    · exact small d (by decide) (by decide)
    · exact small d (by decide) (by decide)
    · exact small d (by decide) (by decide)
    · exact small d (by decide) (by decide)
    · exact ne ((Nat.prime_dvd_prime_iff_eq yp (by norm_num)).mp d)
  exact uf

theorem support {y u:ℕ} (yp:y.Prime) (up:u.Prime) (lo:40423≤y) (ne:y≠65537)
    (ul:193≤u) (yc:192∣y-1) (div:y∣2^(16*u)+1) : 192*u∣y-1 := by
  have uf:=index_dvd yp up lo ne div
  have cp:Nat.Coprime 192 u:=(up.coprime_iff_not_dvd.mpr (fun h=>by have:=Nat.le_of_dvd (by decide : 0<192) h; omega)).symm
  exact cp.mul_dvd_of_dvd_of_dvd yc uf

end FermatExceptionalIndex

/- The fixed Fermat prime cannot divide the odd binary multiplier.
Every prime on a binary layer with odd multiplier is one modulo 32. -/
namespace FermatExceptionalBase
open FermatK4MultiplierWindow FermatK4CutoffPrimes

theorem binary_residue {p m:ℕ} (hp:p.Prime) (p2:p≠2) (div:p∣2^(16*m)+1) : 32∣p-1 := by
  let _ : Fact p.Prime:=⟨hp⟩
  let x:ZMod p:=(2:ZMod p)^m
  have neg:x^16 = -1:=by
    have z:= (ZMod.natCast_eq_zero_iff _ _).mpr div
    push_cast at z
    simpa only [x,←pow_mul,Nat.mul_comm m 16] using eq_neg_of_add_eq_zero_left z
  have nx:x≠0:=by
    intro e
    rw [e,zero_pow (by decide : 16≠0)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  have nminus:(-1:ZMod p)≠1:=by
    intro h
    have z:(2:ZMod p)=0:=by linear_combination -h
    have d:p∣2:=(ZMod.natCast_eq_zero_iff _ _).mp z
    exact p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)
  have ord:orderOf x=32:=by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · rw [show 32=16*2 by decide,pow_mul,neg]; norm_num
    · intro q qp qm
      have q2:q=2:=by
        apply (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
        exact qp.dvd_of_dvd_pow (show q∣2^5 from qm)
      subst q
      simpa only [show (32:ℕ)/2=16 by decide,neg] using nminus
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one nx

private def block : ℕ := (2^(16*65537)+1)/65537^2
private theorem index_rows : (List.range 260).all (fun k=>
    decide (k=0 ∨ ¬65537*k+1∣2^(16*65537)+1))=true := by decide +kernel

theorem no65537 {n y m:ℕ} (h:Branch n y m) : ¬65537∣m := by
  intro dm
  have wb:block∣2^(16*65537)+1:=by decide +kernel
  have cop:block.Coprime (2*5*65537):=by decide +kernel
  have yl:=h.lower
  have yh:=h.upper
  have yb:=FermatK4BinaryMultiplier.forced h.perfect h.repeats (by omega) h.known h.gap
    (binary h) (wb.trans (layer h dm)) (by decide +kernel : block%3=2) cop
  have yp:=((h.repeats y).mp (by simp)).1
  have ne:y≠65537:=by
    intro eq
    rw [eq] at yb
    exact (by decide +kernel : ¬65537∣block) yb
  have ydiv:=yb.trans wb
  have dv:=FermatExceptionalIndex.index_dvd yp (by norm_num : Nat.Prime 65537) yl ne ydiv
  obtain ⟨k,hk⟩:=dv
  have hc:y=65537*k+1:=by omega
  have ub:k<260:=by omega
  have cell:=of_decide_eq_true (List.all_eq_true.mp index_rows k (List.mem_range.mpr ub))
  rcases cell with e|e
  · simp [e] at hc; omega
  · rw [←hc] at e
    exact e ydiv

end FermatExceptionalBase

/- A small, exhaustive index window for a nonsquarefree binary component.
The last theorem also verifies a square factor at the numerical endpoint. -/
namespace FermatExceptionalWindow
open FermatK4MultiplierWindow

private def previous : List ℕ := [229,257,307,311,347,401,463,709,757]
private theorem included : ∀d∈previous,d∈FermatK4MultiplierPrimes.splits.map Prod.fst := by decide +kernel

private def accept (u k:ℕ) : Bool :=
  let y:=32*u*k+1
  if 0<k ∧ 40423≤y ∧ 16*y*u≤795904976 ∧ y∣2^(16*u)+1
  then decide (u=509 ∧ k=6) else true

private def candidate (u:ℕ) : Bool :=
  if 193≤u ∧ u.Prime ∧ u≠251 ∧ u≠353 ∧ u≠421 ∧ u∉previous
  then (List.range 42).all (accept u) else true

set_option maxRecDepth 6000 in
private theorem table : (List.range 1231).all candidate=true := by
  decide +kernel

theorem exceptional {n y m u:ℕ} (h:Branch n y m) (mult:m=y*u) (yp:y.Prime)
    (ne:y≠65537) (yc:32∣y-1) (div:y∣2^(16*u)+1) (cap:n.factorization 2≤795904976) :
    n.factorization 2=795904976 ∧ y=97729 ∧ u=509 := by
  have eq:=h.exponent
  have yl:=h.lower
  have pos:0<u:=by
    by_contra! b
    have uz:u=0:=by omega
    have hm:=h.odd
    simp [mult,uz] at hm
  have total:16*y*u≤795904976:=by simpa only [eq,mult,Nat.mul_assoc] using cap
  have um:u∣m:=mult ▸ dvd_mul_left _ _
  have bound:u≤1230:=by
    have t:16*40423*u≤16*y*u:=Nat.mul_le_mul_right u (Nat.mul_le_mul_left 16 yl)
    omega
  have non1:u≠1:=by
    intro hit
    have dv:y∣65537:=by simpa [hit] using div
    exact ne ((Nat.prime_dvd_prime_iff_eq yp (by norm_num)).mp dv)
  have prime:u.Prime:=by
    by_contra bad
    have sq:=Nat.minFac_sq_le_self pos bad
    have fl:=FermatK4First193.least_prime h (Nat.minFac_prime non1) ((Nat.minFac_dvd u).trans um)
    have ll:193^2 ≤ u.minFac^2:=Nat.pow_le_pow_left fl 2
    omega
  have floor:=FermatK4First193.least_prime h prime um
  have up:=FermatExceptionalIndex.index_dvd yp prime yl ne div
  have cop:Nat.Coprime 32 u:=(prime.coprime_iff_not_dvd.mpr (fun d=>by have:=Nat.le_of_dvd (by decide : 0<32) d; omega)).symm
  obtain ⟨k,hk⟩:=cop.mul_dvd_of_dvd_of_dvd yc up
  have shape:y=32*u*k+1:=by omega
  have kp:0<k:=by
    by_contra! z
    have eq0:k=0:=by omega
    rw [eq0,Nat.mul_zero] at shape
    omega
  have ub:u<1231:=by omega
  have kb:k<42:=by
    by_contra! b
    have v:=Nat.mul_le_mul (Nat.mul_le_mul_left 32 floor) b
    have yb:32*193*42≤y:=by omega
    have t:=Nat.mul_le_mul (Nat.mul_le_mul_left 16 yb) floor
    omega
  have n251:u≠251:=fun hit=>FermatK4CutoffPrimes.no251 h (hit ▸ um)
  have n353:u≠353:=fun hit=>FermatK4MultiplierExtra.no353 h (hit ▸ um)
  have n421:u≠421:=fun hit=>FermatK4CutoffPrimes.no421 h (hit ▸ um)
  have old:u∉previous:=fun hit=>FermatK4MultiplierPrimes.split_excluded h (included _ hit) um
  have row:=List.all_eq_true.mp table u (List.mem_range.mpr ub)
  change candidate u=true at row
  unfold candidate at row
  rw [if_pos ⟨floor,prime,n251,n353,n421,old⟩] at row
  have cell:=List.all_eq_true.mp row k (List.mem_range.mpr kb)
  change accept u k=true at cell
  unfold accept at cell
  dsimp only at cell
  rw [←shape,if_pos ⟨kp,yl,total,div⟩] at cell
  obtain ⟨hu,hk'⟩:=of_decide_eq_true cell
  subst u
  subst k
  norm_num at shape
  exact ⟨by rw [eq,mult,shape],shape,rfl⟩

theorem endpoint : 97729^2∣2^795904976+1 := by
  have cert:FermatK4LucasTable.power (97729^2) 2 795904976=(795904976,9550957440):=by decide +kernel
  have pow:=(F64ThirtyOne.eval_power cert)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  rw [show (2:ZMod (97729^2))^795904976=(9550957440:ZMod (97729^2)) from pow]
  decide +kernel

end FermatExceptionalWindow

/- A repeated prime of the binary component must be a repeated prime of
n. A square at a prime absent from the exponent yields a Wieferich
congruence, using the order argument from the earlier index-four analysis. -/
namespace FermatBinaryLiftActual
open Finset FermatOddSources FermatK4MultiplierWindow FermatK4CutoffPrimes

private theorem wieferich_from_square {b a p : ℕ} (pp : p.Prime) (gt : 2<p) (off : ¬p∣a)
    (base : ¬p∣b) (square : p^2 ∣ b^a+1) : b^(p-1) ≡ 1 [MOD p^2] := by
  let r := orderOf (b:ZMod (p^2))
  have zero := (ZMod.natCast_eq_zero_iff (b^a+1) (p^2)).mpr square
  push_cast at zero
  have neg : (b:ZMod (p^2))^a = -1 := eq_neg_of_add_eq_zero_left zero
  have twice : (b:ZMod (p^2))^(a*2)=1 := by rw [pow_mul,neg]; norm_num
  have rl : r∣a*2 := orderOf_dvd_of_pow_eq_one twice
  have no2 : ¬p∣2 := fun d=>(Nat.not_le.mpr gt) (Nat.le_of_dvd (by decide) d)
  have pcop := (pp.coprime_iff_not_dvd.mpr (fun dv=>(pp.dvd_mul.mp dv).elim off no2)).symm
  have cop : r.Coprime p := pcop.of_dvd_left rl
  have twop := (pp.coprime_iff_not_dvd.mpr base).symm
  have euler := Nat.ModEq.pow_totient (twop.pow_right 2)
  rw [Nat.totient_prime_pow_succ pp 1,pow_one] at euler
  have ep : (b:ZMod (p^2))^(p*(p-1))=1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr euler
  have next : r∣p-1 := cop.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one ep)
  obtain ⟨j,hj⟩ := next
  have final : (b:ZMod (p^2))^(p-1)=1 := by rw [hj,pow_mul,pow_orderOf_eq_one,one_pow]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using final)

theorem necessary {n y m:ℕ} (h:Branch n y m)
    (test:∀p:ℕ,40423≤p → p<17000000 → 32∣p-1 → ¬(2^(p-1) ≡ 1 [MOD p^2]))
    (bad:¬Squarefree (2^n.factorization 2+1)) :
    ∃u:ℕ,m=y*u ∧ y≠65537 ∧ 32∣y-1 ∧ y∣2^(16*u)+1 := by
  rw [Nat.squarefree_iff_prime_squarefree] at bad
  push Not at bad
  obtain ⟨p,hp,sq⟩:=bad
  rw [←pow_two] at sq
  have pd: p∣2^n.factorization 2+1:=(dvd_pow_self p (by decide : 2≠0)).trans sq
  have eq:=h.exponent
  have a1:0<n.factorization 2:=by have := Nat.odd_iff.mp h.odd; omega
  have p2:p≠2:=by
    intro hit
    rw [hit] at pd
    have de:2∣2^n.factorization 2:=dvd_pow_self _ (by omega)
    exact (by decide : ¬(2:ℕ)∣1) ((Nat.dvd_add_right de).mp pd)
  have comp:(2^n.factorization 2+1)∣2*n:=by
    rw [←total h.perfect]
    simpa only [shift,add_comm] using Finset.dvd_prod_of_mem (shift n) (binary h)
  have pn:p^2∣n:=(((Nat.coprime_primes hp Nat.prime_two).mpr p2).pow_left 2).dvd_of_dvd_mul_left (sq.trans comp)
  have mem: p∈({65537,y}:Finset ℕ):=(h.repeats p).mpr ⟨hp,p2,pn⟩
  simp only [mem_insert,mem_singleton] at mem
  have yl:=h.lower
  have yh:=h.upper
  have lo:40423≤p:=by rcases mem with e|e <;> omega
  have hi:p<17000000:=by rcases mem with e|e <;> omega
  have binaryDiv:p∣2^(16*m)+1:=eq ▸ pd
  have res:=FermatExceptionalBase.binary_residue hp p2 binaryDiv
  have divides:p∣n.factorization 2:=by
    by_contra no
    have off:¬p∣2:=by intro yes; have:=Nat.le_of_dvd (by decide : 0<2) yes; omega
    exact test p lo hi res (wieferich_from_square hp (by omega) no off sq)
  rw [eq] at divides
  have pm:p∣m:=(hp.dvd_mul.mp divides).resolve_left (fun yes=>by
    have:=Nat.le_of_dvd (by decide : 0<16) yes; omega)
  have nz:p≠65537:=fun hit=>FermatExceptionalBase.no65537 h (hit ▸ pm)
  obtain rfl:=mem.resolve_left nz
  obtain ⟨u,mu⟩:=pm
  refine ⟨u,mu,nz,res,?_⟩
  let _ : Fact p.Prime:=⟨hp⟩
  have dd:(p∣2^((16*u)*p)+1):=by
    rw [mu] at binaryDiv
    rwa [show 16*u*p=16*(p*u) by ring]
  have zero:((2:ZMod p)^(16*u))^p+1=0:=by
    have h0:(((2^((16*u)*p)+1:ℕ):ZMod p))=0:=(ZMod.natCast_eq_zero_iff _ _).mpr dd
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,pow_mul] using h0
  rw [ZMod.pow_card] at zero
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using zero

theorem endpoint_only {n y m:ℕ} (h:Branch n y m)
    (test:∀p:ℕ,40423≤p → p<17000000 → 32∣p-1 → ¬(2^(p-1) ≡ 1 [MOD p^2]))
    (cap:n.factorization 2≤795904976) (bad:¬Squarefree (2^n.factorization 2+1)) :
    n.factorization 2=795904976 ∧ y=97729 := by
  obtain ⟨u,mul,ne,res,div⟩:=necessary h test bad
  have yp:=((h.repeats y).mp (by simp)).1
  have e:=FermatExceptionalWindow.exceptional h mul yp ne res div cap
  exact ⟨e.1,e.2.1⟩

end FermatBinaryLiftActual

/- Sharp finite threshold for squarefreeness of the binary component in
the index-four two-repeat branch. The equality case is a necessary
condition on a unitary perfect number. -/
namespace FermatBinaryLiftFinal
open FermatK4MultiplierWindow

theorem endpoint_only {n y m:ℕ} (h:Branch n y m) (cap:n.factorization 2≤795904976)
    (bad:¬Squarefree (2^n.factorization 2+1)) : n.factorization 2=795904976 ∧ y=97729 :=
  FermatBinaryLiftActual.endpoint_only h (fun _=>FermatBinaryLiftTable.window) cap bad

theorem squarefree {n y m:ℕ} (h:Branch n y m) (lt:n.factorization 2<795904976) :
    Squarefree (2^n.factorization 2+1) := by
  by_contra bad
  exact (Nat.ne_of_lt lt) (endpoint_only h lt.le bad).1

theorem iff_below {n y m:ℕ} (h:Branch n y m) (cap:n.factorization 2≤795904976) :
    Squarefree (2^n.factorization 2+1) ↔ n.factorization 2<795904976 := by
  refine ⟨?_,squarefree h⟩
  intro sf
  by_contra! no
  have eq:n.factorization 2=795904976:=by omega
  have off:¬97729*97729∣2^n.factorization 2+1:=
    (Nat.squarefree_iff_prime_squarefree.mp sf) 97729 (by norm_num1)
  exact off (by simpa only [eq,←pow_two] using FermatExceptionalWindow.endpoint)

end FermatBinaryLiftFinal
