import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-! Extend the small-Fermat-factor theorem of @jaredsaintaubin in
#52513 to the first possible factor that is 2 modulo 3. Every
candidate in the added interval is 1025 modulo 1536. An actual
Fermat divisor in this range has power-of-two order dividing 2^21.
We check the 901 candidate residues using the same verified modular
squaring identity as #52513. -/
namespace FermatMinorityWindow7933
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.Arithmetic

private def value (i : ℕ) := 1040897+1536*i
private def residue (p : ℕ) := (fun x : ℕ=>x*x%p)^[21] (2%p)
private def Check (b : ℕ) : Prop := ∀i:Fin 32,32*b+i.val<901 →
  residue (value (32*b+i.val)) ≠ 1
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

private theorem blocks (b : Fin 29) : Check b.val := by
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

private theorem finite_check (i : ℕ) (h : i<901) : residue (value i)≠1 := by
  let b : Fin 29 := ⟨i/32,by omega⟩
  let j : Fin 32 := ⟨i%32,Nat.mod_lt _ (by decide)⟩
  have eq : 32*b.val+j.val=i := by dsimp [b,j]; omega
  have chk := blocks b j (by omega)
  rwa [eq] at chk

theorem index_or_floor {p k : ℕ} (pr : p.Prime) (dv : p∣Nat.fermatNumber k)
    (low : 7≤k) (r3 : p%3=2) : k=11 ∨ k=12 ∨ 2424833≤p := by
  by_cases little : p<1040000
  · rcases smallFermatIndex pr dv low little with a|b
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
  right; right
  by_contra! cap
  have pos := pr.one_lt
  obtain ⟨w,hw⟩ := Nat.fermat_primeFactors_one_lt k p (by omega) pr dv
  have pform : p=1+2^(k+2)*w := by simpa only [Nat.add_comm,Nat.mul_comm] using hw
  have dpow : 2^(k+2)∣p-1 := ⟨w,by omega⟩
  have base : 512∣p-1 := (show 2^9∣2^(k+2) from Nat.pow_dvd_pow 2 (by omega)).trans dpow
  obtain ⟨v,hv⟩ := base
  have rem : v%3=2 := by omega
  let i := v/3-677
  have factor : p=value i := by dsimp [value,i]; omega
  have endI : i<901 := by dsimp [value] at factor; omega
  have dlim := Nat.le_of_dvd (by omega : 0<p-1) dpow
  have kl : k+1≤21 := by
    by_contra! big
    have lim := Nat.pow_le_pow_right (by decide : 0<2) (show 22≤k+2 by omega)
    norm_num at lim
    omega
  have zero := (ZMod.natCast_eq_zero_iff (Nat.fermatNumber k) p).mpr dv
  change (((2:ℕ)^(2^k)+1:ℕ):ZMod p)=0 at zero
  push_cast at zero
  have neg : (2:ZMod p)^(2^k) = -1 := by linear_combination zero
  have per : (2:ZMod p)^(2^(k+1))=1 := by rw [pow_succ (2:ℕ) k,pow_mul,neg]; norm_num
  obtain ⟨u,hu⟩ := Nat.pow_dvd_pow 2 kl
  have one : (2:ZMod p)^(2^21)=1 := by rw [hu,pow_mul,per,one_pow]
  have cast : (((2:ℕ)^(2^21):ℕ):ZMod p)=(1:ℕ) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using one
  have eq := (ZMod.natCast_eq_natCast_iff' ((2:ℕ)^(2^21)) 1 p).mp cast
  have hit : residue p=1 := by
    unfold residue
    rw [sqResidue_correct]
    simpa only [Nat.mod_eq_of_lt pos] using eq
  exact finite_check i endI (factor ▸ hit)

theorem floor {p k : ℕ} (pr : p.Prime) (dv : p∣Nat.fermatNumber k)
    (low : 7≤k) (r3 : p%3=2) (e11 : k≠11) (e12 : k≠12) : 2424833≤p :=
  ((index_or_floor pr dv low r3).resolve_left e11).resolve_left e12

end FermatMinorityWindow7933

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n hn two five S spec large y z k m w pair lt small low odd eq wm wr wd
  have single (p:ℕ) (pr:p.Prime) (ne:p≠2) (lo:p<25000) : ¬p^2∣n :=
    fun sq=>(Nat.not_le_of_gt lo) (large p ((spec p).mpr ⟨pr,ne,sq⟩))
  have card : S.card=2 := by simp [pair,lt.ne]
  have no (bad : k=11 ∨ k=12) : False := by
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.Arithmetic.twoIndicesRequireThree hn two five
      (single 3 Nat.prime_three (by decide) (by decide)) (single 5 (by norm_num) (by decide) (by decide))
      spec odd eq bad
    omega
  have ex11 : k≠11 := fun e=>no (Or.inl e)
  have ex12 : k≠12 := fun e=>no (Or.inr e)
  have big := FermatMinorityWindow7933.floor ((spec w).mp wm).1 wd low wr ex11 ex12
  rw [pair,Finset.mem_insert,Finset.mem_singleton] at wm
  have same : w=z := wm.resolve_left (by omega)
  exact ⟨same,same ▸ big,ex11,ex12⟩
