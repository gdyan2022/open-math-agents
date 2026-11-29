import BinaryMultiplierExtension
import BinaryModularPower

/-! If 193 divides the odd multiplier, its new binary cofactor has at
least two distinct ordinary prime factors exceeding fifty million. The
finite test covers every integer congruent to one modulo 6176 below
the cutoff. It uses no prior factorization of the cofactor. -/
namespace FermatK4Layer193
open Finset FermatOddSources FermatK4MultiplierWindow FermatK4CutoffPrimes FermatActualExterior

def cofactor : ℕ := (2^3088+1)/65537

private theorem divides_layer : cofactor∣2^(16*193)+1 := by decide +kernel
private theorem positive : 1<cofactor := by decide +kernel

private theorem pow_test (p e : ℕ) : p∣2^e-1 ↔ (2:ZMod p)^e=1 := by
  have bound : 1 ≤ (2:ℕ)^e := Nat.succ_le_of_lt (pow_pos (by decide : 0<2) _)
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub bound,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,sub_eq_zero]

private theorem periods : ∀r∈(6176:ℕ).divisors,r∣3088 ∨ r∣32 ∨ r=6176 := by decide +kernel

theorem exact_order {p : ℕ} (pp : p.Prime) (pd : p∣cofactor) :
    orderOf (2:ZMod p)=6176 ∧ 6176∣p-1 := by
  haveI : Fact p.Prime := ⟨pp⟩
  have pt : p≠2 := fun e=>(by decide +kernel : ¬2∣cofactor) (e ▸ pd)
  have nz : (2:ZMod p)≠0 := (ZMod.natCast_eq_zero_iff 2 p).not.mpr
    (fun h=>pt ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))
  let r := orderOf (2:ZMod p)
  have rd : r∣6176 := orderOf_dvd_of_pow_eq_one ((pow_test p 6176).mp
    (pd.trans (by decide +kernel : cofactor∣2^6176-1)))
  have impossible (e : ℕ) (cop : cofactor.Coprime (2^e-1)) (dl : r∣e) : False := by
    have both := Nat.dvd_gcd pd ((pow_test p e).mpr (orderOf_dvd_iff_pow_eq_one.mp dl))
    rw [cop.gcd_eq_one] at both
    exact pp.not_dvd_one both
  have re : r=6176 := by
    rcases periods r (Nat.mem_divisors.mpr ⟨rd,by decide⟩) with h|h|h
    · exact False.elim (impossible 3088 (by decide +kernel) h)
    · exact False.elim (impossible 32 (by decide +kernel) h)
    · exact h
  exact ⟨re,re ▸ ZMod.orderOf_dvd_card_sub_one nz⟩

private def clear (b : ℕ) : Bool := (List.range 64).all (fun j=>
  decide (¬6176*(64*b+j+1)+1∣cofactor))

private theorem rows : (List.range 127).all clear=true := by decide +kernel

theorem prime_floor {p : ℕ} (pp : p.Prime) (pd : p∣cofactor) : 50000000<p := by
  by_contra! lo
  obtain ⟨k,hk⟩ := (exact_order pp pd).2
  have p2 := pp.two_le
  let j:=k-1
  have hb : j/64<127 := by dsimp [j]; omega
  have h := List.all_eq_true.mp rows (j/64) (List.mem_range.mpr hb)
  have no := of_decide_eq_true (List.all_eq_true.mp h (j%64)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide : 0<64))))
  change ¬6176*(64*(j/64)+j%64+1)+1∣cofactor at no
  have eq : 6176*(64*(j/64)+j%64+1)+1=p := by dsimp [j]; omega
  exact no (eq ▸ pd)

theorem composite {n y m : ℕ} (h : Branch n y m) (dm : 193∣m) : ¬cofactor.Prime := by
  intro cp
  exact shifted (d:=193) (q:=cofactor) (r:=727) h cp (by decide +kernel) divides_layer
    (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel) dm

theorem supported {n y m : ℕ} (h : Branch n y m) (dm : 193∣m) :
    cofactor.primeFactors⊆ordinary n {65537,y} := by
  intro p pm
  have pp := Nat.prime_of_mem_primeFactors pm
  have pd := Nat.dvd_of_mem_primeFactors pm
  have hi := prime_floor pp pd
  have hy := h.upper
  have p2 : p≠2 := by omega
  have root := entry h dm pp p2 (pd.trans divides_layer)
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨p2,root⟩,by simp only [mem_insert,mem_singleton]; omega⟩

theorem squarefree {n y m : ℕ} (h : Branch n y m) (dm : 193∣m) : Squarefree cofactor := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p pp sq
  have pd := (dvd_mul_right p p).trans sq
  have pm := supported h dm (Nat.mem_primeFactors.mpr ⟨pp,pd,(Nat.zero_lt_of_lt positive).ne'⟩)
  have p2 := (prime pm).2
  have adv := (((sq.trans divides_layer).trans (layer h dm)).trans (dvd_prod_of_mem (shift n) (binary h)))
  rw [total h.perfect,←pow_two] at adv
  have cop := ((Nat.coprime_primes pp Nat.prime_two).mpr p2).pow_left 2
  exact (mem_filter.mp pm).2 ((h.repeats p).mpr ⟨pp,p2,cop.dvd_of_dvd_mul_left adv⟩)

theorem two_primes {n y m : ℕ} (h : Branch n y m) (dm : 193∣m) : 2 ≤ cofactor.primeFactors.card := by
  have cp := composite h dm
  have eq := Nat.prod_primeFactors_of_squarefree (squarefree h dm)
  have nonempty := Nat.nonempty_primeFactors.mpr positive
  have pos := card_pos.mpr nonempty
  by_contra! lo
  obtain ⟨p,hp⟩ := card_eq_one.mp (show cofactor.primeFactors.card=1 by omega)
  have pp := Nat.prime_of_mem_primeFactors (show p∈cofactor.primeFactors by rw [hp]; exact mem_singleton_self _)
  rw [hp,prod_singleton] at eq
  exact cp (eq ▸ pp)

end FermatK4Layer193

/- A base-three modular certificate shows that the 193 cofactor has
at least two distinct primes without assuming a unitary perfect number.
No prime divisor satisfies the local divisibility condition in Korselt's
criterion. -/
namespace FermatK4Universal193
open Finset FermatK4Layer193

theorem obstruction {N a R p e : ℕ} (n0 : 1 ≤ N) (pp : p.Prime) (pd : p∣N) (pa : ¬p∣a)
    (cop : N.Coprime (R+(N-1))) (trace : (R:ZMod N)=(a:ZMod N)^e) : ¬p-1∣e := by
  let _ : Fact p.Prime := ⟨pp⟩
  have eq := (ZMod.natCast_eq_natCast_iff R (a^e) N).mp (by simpa only [Nat.cast_pow] using trace)
  have small := (ZMod.natCast_eq_natCast_iff R (a^e) p).mpr (eq.of_dvd pd)
  rw [Nat.cast_pow] at small
  rintro ⟨k,hk⟩
  have nz := (ZMod.natCast_eq_zero_iff a p).not.mpr pa
  have one : (R:ZMod p)=1 := by
    rw [small,hk,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow]
  have zero := (ZMod.natCast_eq_zero_iff N p).mpr pd
  have dv : p∣R+(N-1) := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_add,Nat.cast_sub n0,Nat.cast_one,one,zero]; ring)
  exact pp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd pd dv)

private def value := FermatK4RadixPower.run cofactor 3 768 (cofactor-1)

set_option maxRecDepth 4096 in
private theorem cert : cofactor.Coprime (value+(cofactor-1)) := by decide +kernel

theorem no_period {p : ℕ} (pp : p.Prime) (pd : p∣cofactor) : ¬p-1∣cofactor-1 := by
  have np : ¬p∣3 := fun h=>by have := Nat.le_of_dvd (by decide : 0<3) h; have := prime_floor pp pd; omega
  exact obstruction (a:=3) (R:=value) (by decide +kernel) pp pd np cert
    (FermatK4RadixPower.correct cofactor 3 768 (cofactor-1) (by decide +kernel))

theorem two_primes : 2 ≤ cofactor.primeFactors.card := by
  have gt : 1<cofactor := by decide +kernel
  have pos := card_pos.mpr (Nat.nonempty_primeFactors.mpr gt)
  by_contra! lo
  obtain ⟨p,hp⟩ := card_eq_one.mp (show cofactor.primeFactors.card=1 by omega)
  have mp : p∈cofactor.primeFactors := by rw [hp]; exact mem_singleton_self _
  have eq := Nat.prod_primeFactors_pow_factorization (Nat.zero_lt_of_lt gt).ne'
  rw [hp,prod_singleton] at eq
  apply no_period (Nat.prime_of_mem_primeFactors mp) (Nat.dvd_of_mem_primeFactors mp)
  calc p-1 ∣ p^cofactor.factorization p-1 := Nat.sub_one_dvd_pow_sub_one p _
       _ = cofactor-1 := congrArg (fun x : ℕ=>x-1) eq.symm

end FermatK4Universal193

/- A finite multiple of all integers up to 3000 strengthens the
base-three obstruction in the 193 layer. For a semiprime cofactor, both
primes must have a large part of their predecessor not shared by the
other predecessor. -/
namespace FermatK4Period193
open FermatK4Layer193 FermatK4Universal193

-- This is lcm(1,...,3000). Only its divisibility properties are needed.
private def multiplier : ℕ := 0x32b74b50b58e58aa3dc94360366cb7907db8851a75566aaaf3c80507e6f0a8ca35f0be21703da7b2ce0753a3635d50e9e3b8b8101f407f3778c51db6a852ae8ffabb00b8df51e3d635b29236d83da54b6d874fd886a83cd16593ea46d3a1ede815b9d1e378bcba478c4e96e315dac3252c9cd474a58f0c007f620c9269aaccee71661f34456590987bd21894d05406fffec3768c03c47543df7a0f2d8b99016c391aaa2d02f2c6bd317bf207eb84314dcecf4beabaa06a2968d143bc091731cfb678f87554d9cc601da5d44ef13a9e0c97469340067cab775ee93dc8cab14d8eaa36f2dc900b92f0ef021944ead145c363fcdc757c0f0dcadce0771c533b39529b584b9ea3d15a8724e724e75fac304b12474479db1f3ef296a4865653f17f439f09476b0518beadfd46d3d0f012dd0845299c00e1ecdfbe0d5a1af2ab39fe6420fe1d9e56e7485473726a93e964205c558a13637b693d914223b844bc75f4fa91bb41fcd796e8d973b417ab986b5a212c9be33c49233888dc12184fdc70d91b3f23a9bd9e836fc2a1cd414245ad08500745910807ac62afdda844da8d69c06a4f8192e9bc128f02a17b01b2e37e043620467f7ee03dfab04720c8e83209ec83dfcd2a877d3476bdaf70d83056c29311cd596f522085967dffb95ee63b6b6243088a446e732d80ae685e0033ed61cf44e7e86895b27b198b15128366b37879732658633f9a7921bc655974430c8c616f05489fbb0146d846e2a9c4c6800
private def row (b : ℕ) : Bool := (List.range 64).all fun i=>
  let k:=64*b+i+1
  decide (k ≤ 3000 → k∣multiplier)
private theorem all_rows : (List.range 47).all row=true := by decide +kernel

private theorem covers {k : ℕ} (kp : 0 < k) (small : k ≤ 3000) : k∣multiplier := by
  let j:=k-1
  have b := List.all_eq_true.mp all_rows (j/64) (List.mem_range.mpr (by dsimp [j]; omega))
  have h := of_decide_eq_true (List.all_eq_true.mp b (j%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide : 0<64))))
  change 64*(j/64)+j%64+1 ≤ 3000 → 64*(j/64)+j%64+1∣multiplier at h
  have eq : 64*(j/64)+j%64+1=k := by dsimp [j]; omega
  rw [eq] at h
  exact h small

private def E := multiplier*(cofactor-1)
private def residue := FermatK4RadixPower.run cofactor 3 1860 E

set_option maxRecDepth 8192 in
private theorem valid : cofactor.Coprime (residue+(cofactor-1)) := by decide +kernel

theorem unshared {p : ℕ} (pp : p.Prime) (pd : p∣cofactor) :
    3000 < (p-1)/Nat.gcd (p-1) (cofactor-1) := by
  have p3 : ¬p∣3 := fun h=>by have := Nat.le_of_dvd (by decide : 0<3) h; have := prime_floor pp pd; omega
  have no : ¬p-1∣E := obstruction (a:=3) (R:=residue) (by decide +kernel) pp pd p3 valid
    (FermatK4RadixPower.correct cofactor 3 1860 E (by decide +kernel))
  let g:=(p-1).gcd (cofactor-1)
  let s:=(p-1)/g
  have id : s*g=p-1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have sp : 0 < s := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,zero_mul] at id
    have := pp.two_le
    omega
  by_contra! small
  exact no (calc p-1 = s*g := id.symm
                 _ ∣ E := Nat.mul_dvd_mul (covers sp small) (Nat.gcd_dvd_right _ _))

private theorem common {p q : ℕ} (pp : 0 < p) (qp : 0 < q) :
    (p-1).gcd (p*q-1)=(p-1).gcd (q-1) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pp.ne'
  rw [Nat.succ_sub_one,Nat.succ_mul,Nat.add_sub_assoc qp,Nat.gcd_mul_left_add_right]

theorem semiprime {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (eq : cofactor=p*q) :
    3000 < (p-1)/Nat.gcd (p-1) (q-1) ∧ 3000 < (q-1)/Nat.gcd (p-1) (q-1) := by
  have pdiv : p∣cofactor := eq ▸ dvd_mul_right p q
  have qdiv : q∣cofactor := eq ▸ dvd_mul_left q p
  have ph := unshared pp pdiv
  have qh := unshared qp qdiv
  rw [eq,common pp.pos qp.pos] at ph
  rw [eq,Nat.mul_comm p q,common qp.pos pp.pos,Nat.gcd_comm] at qh
  exact ⟨ph,qh⟩

end FermatK4Period193

/- The quadratic character of two and the ordinary residue modulo three
place 37056 in the common divisor used by the period obstruction.
Thus every cofactor prime in the actual branch exceeds 111 million. -/
namespace FermatK4ActualPeriod193
open Finset FermatK4Layer193 FermatK4Period193 FermatK4MultiplierWindow

theorem doubled {p : ℕ} (pp : p.Prime) (pd : p∣cofactor) : 12352∣p-1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  have ⟨ord,div⟩ := exact_order pp pd
  obtain ⟨k,hk⟩ := div
  have pos := pp.two_le
  have nt : p≠2 := by omega
  obtain ⟨s,hs⟩ := (ZMod.exists_sq_eq_two_iff nt).mpr (Or.inl (by omega))
  rw [←pow_two] at hs
  have nz : (2:ZMod p)≠0 := (ZMod.natCast_eq_zero_iff 2 p).not.mpr
    (fun dv=>nt ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dv))
  have sn : s≠0 := by
    intro z
    rw [z,zero_pow (by decide : 2≠0)] at hs
    exact nz hs
  have half : (2:ZMod p)^((p-1)/2)=1 := by
    rw [hs,←pow_mul,show 2*((p-1)/2)=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one sn
  have ordhalf := orderOf_dvd_of_pow_eq_one half
  rw [ord] at ordhalf
  obtain ⟨j,hj⟩ := ordhalf
  exact ⟨j,by omega⟩

theorem prime_floor {n y m p : ℕ} (h : Branch n y m) (dm : 193∣m) (pp : p.Prime) (pd : p∣cofactor) :
    111205057 ≤ p := by
  have low := h.lower
  have big := FermatK4Layer193.prime_floor pp pd
  have large (r : ℕ) (hr : r∈({65537,y}:Finset ℕ)) : 25000 ≤ r := by
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with eq|eq <;> omega
  have res := (FermatTwoEven7933.ordinary_data h.perfect h.repeats large h.known h.gap).2.2 p
    (supported h dm (Nat.mem_primeFactors.mpr ⟨pp,pd,by decide +kernel⟩)) (by omega)
  have three : 3∣p-1 := Nat.dvd_of_mod_eq_zero (by omega)
  have both : 37056∣p-1 := (by decide : Nat.Coprime 3 12352).mul_dvd_of_dvd_of_dvd three (doubled pp pd)
  have gs := Nat.gcd_pos_of_pos_left (cofactor-1) (by omega : 0 < p-1)
  have ge : 37056 ≤ Nat.gcd (p-1) (cofactor-1) :=
    Nat.le_of_dvd gs (Nat.dvd_gcd both (by decide +kernel))
  have cap := Nat.mul_le_mul (show 3001 ≤ (p-1)/Nat.gcd (p-1) (cofactor-1) from unshared pp pd) ge
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at cap
  omega

end FermatK4ActualPeriod193
