import BinarySquarefreeBound

/-! Extend the earlier FermatExceptionalWindow sieve on the original rank-two branch.
The three split checks are exact. The 383 factor is from FactorDB entry
1000000000012156152. The 373 factor appears in Brent/FactInt brfac2 at
one-based index 11936. The fixed 509-partner certificate uses modular powers. -/
namespace FermatExtendedSquarefreeWindow
open FermatK4MultiplierWindow

private def previous : List ℕ := [229,257,269,307,311,347,401,431,463,479,709,757,809,887,997]
private theorem included : ∀d∈previous,d∈FermatK4MultiplierPrimes.splits.map Prod.fst := by decide +kernel

private def extra : List ℕ := [373,383,1009]

private theorem extra_excluded {n y m d:ℕ} (h:Branch n y m) (mem:d∈extra) : ¬d∣m := by
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact FermatK4MultiplierWindow.split h
      (by decide +kernel : valid 373 502541921961807772481 = true)
  · exact FermatK4MultiplierWindow.split h
      (by decide +kernel : valid 383 525506638652514469821889568897 = true)
  · exact FermatK4MultiplierWindow.split h
      (by decide +kernel : valid 1009 64577 = true)

private def accept (u k:ℕ) : Bool :=
  let y:=32*u*k+1
  if 0<k ∧ 40423≤y ∧ 16*y*u≤1929379895 ∧ y∣FermatK4RadixPower.run y 2 4 (16*u)+1
  then decide (u=509 ∧ k=6) else true

private def candidate (u:ℕ) : Bool :=
  if 193≤u ∧ u.Prime ∧ u≠251 ∧ u≠353 ∧ u≠421 ∧ u∉previous ∧ u∉extra
  then (List.range (1929379895/(512*u*u)+1)).all (accept u) else true

private def block (i:ℕ) := (List.range 128).all (fun b=>candidate (128*i+b))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block0 : block 0=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block1 : block 1=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block2 : block 2=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block3 : block 3=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block4 : block 4=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block5 : block 5=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block6 : block 6=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block7 : block 7=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block8 : block 8=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block9 : block 9=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block10 : block 10=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block11 : block 11=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block12 : block 12=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block13 : block 13=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block14 : block 14=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block15 : block 15=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block16 : block 16=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block17 : block 17=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block18 : block 18=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block19 : block 19=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block20 : block 20=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block21 : block 21=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block22 : block 22=true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem block23 : block 23=true := by decide +kernel

private theorem blocks (i : Fin 24) : block i.val=true := by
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

theorem exceptional {n y m u:ℕ} (h:Branch n y m) (mult:m=y*u) (yp:y.Prime)
    (ne:y≠65537) (yc:32∣y-1) (div:y∣2^(16*u)+1) (cap:n.factorization 2≤1929379895) :
    n.factorization 2=795904976 ∧ y=97729 ∧ u=509 := by
  have eq:=h.exponent
  have yl:=h.lower
  have pos:0<u:=by
    by_contra! b
    have uz:u=0:=by omega
    have hm:=h.odd
    simp [mult,uz] at hm
  have total:16*y*u≤1929379895:=by simpa only [eq,mult,Nat.mul_assoc] using cap
  have um:u∣m:=mult ▸ dvd_mul_left _ _
  have bound:u≤2983:=by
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
  have ub:u<2984:=by omega
  have kb : k<1929379895/(512*u*u)+1 := by
    have positive : 0<512*u*u := by positivity
    have limit : k*(512*u*u) ≤ 1929379895 := calc
      _ = 16*(32*u*k)*u := by ring
      _ ≤ 16*y*u := Nat.mul_le_mul_right u (Nat.mul_le_mul_left 16 (by omega))
      _ ≤ _ := total
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le positive).mpr limit)
  have n251:u≠251:=fun hit=>FermatK4CutoffPrimes.no251 h (hit ▸ um)
  have n353:u≠353:=fun hit=>FermatK4MultiplierExtra.no353 h (hit ▸ um)
  have n421:u≠421:=fun hit=>FermatK4CutoffPrimes.no421 h (hit ▸ um)
  have old:u∉previous:=fun hit=>FermatK4MultiplierPrimes.split_excluded h (included _ hit) um
  have ex:u∉extra:=fun hit=>extra_excluded h hit um
  have sub:=blocks ⟨u/128,by omega⟩
  have row:=List.all_eq_true.mp sub (u%128) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change candidate (128*(u/128)+u%128)=true at row
  rw [show 128*(u/128)+u%128=u by omega] at row
  change candidate u=true at row
  unfold candidate at row
  rw [if_pos ⟨floor,prime,n251,n353,n421,old,ex⟩] at row
  have cell:=List.all_eq_true.mp row k (List.mem_range.mpr kb)
  change accept u k=true at cell
  unfold accept at cell
  dsimp only at cell
  have short:16*u<16^4:=by omega
  have modular:y∣FermatK4RadixPower.run y 2 4 (16*u)+1:=by
    have target:=(ZMod.natCast_eq_zero_iff _ _).mpr div
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at target ⊢
    rwa [FermatK4RadixPower.correct y 2 4 (16*u) short]
  rw [←shape,if_pos ⟨kp,yl,total,modular⟩] at cell
  obtain ⟨hu,hk'⟩:=of_decide_eq_true cell
  subst u
  subst k
  norm_num at shape
  exact ⟨by rw [eq,mult,shape],shape,rfl⟩

private theorem fixed_witness : 331096470017∣1+2^795904976 :=
  FermatK4RadixPower.divides_sound
    (by decide +kernel : FermatK4RadixPower.divides 331096470017 2 795904976=true)

theorem squarefree {n y m:ℕ} (h:Branch n y m) (cap:n.factorization 2≤1929379895) :
    Squarefree (2^n.factorization 2+1) := by
  by_contra bad
  obtain ⟨u,mult,ne,res,div⟩ := FermatBinaryLiftActual.necessary h (fun _=>FermatBinaryLiftTable.window) bad
  have yp:=((h.repeats y).mp (by simp)).1
  obtain ⟨ae,ye,_⟩:=exceptional h mult yp ne res div cap
  have wb:331096470017∣FermatOddSources.shift n 2:=by
    change 331096470017∣1+2^n.factorization 2
    rw [ae]
    exact fixed_witness
  have yl:=h.lower
  have force:=FermatK4BinaryMultiplier.forced h.perfect h.repeats (by omega) h.known h.gap
    (FermatK4CutoffPrimes.binary h) wb (by decide) (by decide +kernel)
  rw [ye] at force
  exact (by decide +kernel : ¬97729∣331096470017) force

end FermatExtendedSquarefreeWindow
