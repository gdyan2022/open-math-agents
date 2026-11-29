import ThirteenthPrimeIntervals

/-! The reciprocal sum of smooth odd parts after removal of degrees zero,
one and two. The least-prime encoding proves the estimate for arbitrary
finite subsets; both dyadic height and odd part are retained for the leaves. -/
namespace FermatCubicLeaves
open Finset EarlierPairArithmetic.FermatSmoothLeaves EarlierPairArithmetic.FermatExterior
private theorem mixed_parts {S U:Finset ℕ} (sprime:∀p∈S,p.Prime)
    (dis:Disjoint S U) (smooth:∀u∈U,1<u ∧ ∀p:ℕ,p.Prime → p∣u → p∈S)
    (small:(∑p∈S,invN p)<1) :
    (∑u∈U,invN u) ≤ (∑p∈S,invN p)^2/(1-∑p∈S,invN p) := by
  have all : ∀u∈S∪U,1<u ∧ ∀p:ℕ,p.Prime → p∣u → p∈S := by
    intro u mu
    rcases mem_union.mp mu with ms|mt
    · refine ⟨(sprime u ms).one_lt,fun p pp dv=>?_⟩
      exact ((Nat.prime_dvd_prime_iff_eq pp (sprime u ms)).mp dv).symm ▸ ms
    · exact smooth u mt
  have h:=reciprocals all small
  rw [sum_union dis] at h
  have pos:=sub_pos.mpr small
  have hh:=(le_div_iff₀ pos).mp h
  apply (le_div_iff₀ pos).mpr
  nlinarith only [hh]

private theorem halves (J:Finset ℕ) : (∑i∈J,(1/2:ℚ)^i)≤2 := by
  let n:=J.sup id+1
  have sub:J⊆range n:=fun i hi=>mem_range.mpr (Nat.lt_succ_of_le (show i≤J.sup id from le_sup (f:=id) hi))
  calc _ ≤ ∑i∈range n,(1/2:ℚ)^i := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)
       _ ≤ (1/2:ℚ)^0/(1-1/2) := by simpa using (geom_sum_Ico_le_of_lt_one
             (by norm_num : 0≤(1/2:ℚ)) (by norm_num : (1/2:ℚ)<1) (m:=0) (n:=n))
       _ = _ := by norm_num


theorem cubic_parts {S U : Finset ℕ} (sprime : ∀p∈S,p.Prime)
    (smooth : ∀u∈U,1<u ∧ ∀p:ℕ,p.Prime → p∣u → p∈S)
    (nolin : ∀u∈U,u∉S)
    (noquad : ∀u∈U,∀p∈S,∀t∈S,u≠p*t)
    (small : (∑p∈S,invN p)<1) :
    (∑u∈U,invN u) ≤ (∑p∈S,invN p)^3/(1-∑p∈S,invN p) := by
  classical
  let rest := fun u:ℕ=>u/u.minFac
  let V := U.image rest
  let index := fun u:ℕ=>(u.minFac,rest u)
  have recover (u : ℕ) : u.minFac*rest u=u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
  have member (u : ℕ) (mu : u∈U) : u.minFac∈S :=
    (smooth u mu).2 _ (Nat.minFac_prime (smooth u mu).1.ne') (Nat.minFac_dvd u)
  have restOut (u : ℕ) (mu : u∈U) : rest u∉S :=
    fun m=>noquad u mu _ (member u mu) _ m (recover u).symm
  have dis : Disjoint S V := by
    apply disjoint_left.mpr
    intro t ts tv
    obtain ⟨u,mu,rfl⟩ := mem_image.mp tv
    exact restOut u mu ts
  have vgood (v : ℕ) (mv : v∈V) : 1<v ∧ ∀p:ℕ,p.Prime → p∣v → p∈S := by
    obtain ⟨u,mu,rfl⟩ := mem_image.mp mv
    have eq := recover u
    constructor
    · by_contra! low
      rcases (show rest u=0 ∨ rest u=1 by omega) with h|h
      · rw [h,mul_zero] at eq
        have := (smooth u mu).1
        omega
      · rw [h,mul_one] at eq
        exact nolin u mu (eq ▸ member u mu)
    · intro p pp pd
      exact (smooth u mu).2 p pp (pd.trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd u)))
  have scalar := mixed_parts sprime dis vgood small
  have pos : 0 ≤ ∑p∈S,invN p := sum_nonneg (fun p _=>by unfold invN; positivity)
  have inj : Function.Injective index := by
    intro a b eq
    simpa only [index,recover] using congrArg (fun x:ℕ×ℕ=>x.1*x.2) eq
  let f := fun x:ℕ×ℕ=>invN x.1*invN x.2
  have splits (u : ℕ) : invN u=f (index u) := by
    calc invN u=invN (u.minFac*rest u) := congrArg invN (recover u).symm
         _=f (index u) := by simp [f,index,invN,one_div,mul_comm]
  have sub : U.image index ⊆ S×ˢV := by
    intro t mt
    obtain ⟨u,mu,rfl⟩ := mem_image.mp mt
    exact mem_product.mpr ⟨member u mu,mem_image_of_mem rest mu⟩
  calc (∑u∈U,invN u) = ∑t∈U.image index,f t := by
         rw [sum_image inj.injOn]
         exact sum_congr rfl (fun u _=>splits u)
       _ ≤ ∑t∈S×ˢV,f t := sum_le_sum_of_subset_of_nonneg sub (fun t _ _=>by dsimp [f,invN]; positivity)
       _ = (∑p∈S,invN p)*(∑v∈V,invN v) := by rw [sum_product]; simp only [f,←mul_sum,←sum_mul]
       _ ≤ _ := (mul_le_mul_of_nonneg_left scalar pos).trans_eq (by ring)

def firstTwo (y z : ℕ) : Finset ℕ := {y,z,y^2,y*z,z^2}

theorem cubic {y z : ℕ} (ne:y≠z) (yp:y.Prime) (zp:z.Prime) (yl:25000≤y) (zl:25000≤z)
    (L:Finset ℕ) (lo:∀q∈L,3≤q) (leaf:∀q∈L,2∣q+1 ∧ oddPart q≠1 ∧
      ∀r:ℕ,r.Prime → r≠2 → r∣q+1 → r∈({y,z}:Finset ℕ))
    (except:∀q∈L,oddPart q∉firstTwo y z) {w:ℕ→ℚ}
    (bound:∀q∈L,w q≤2/((q:ℚ)-1)) :
    (∑q∈L,w q) ≤ 4*(invN y+invN z)^3/(1-(invN y+invN z)) ∧
      (∑q∈L,w q) ≤ 3/1000000000000 := by
  let S:Finset ℕ:={y,z}
  let U:=L.image oddPart
  let j:=fun q:ℕ=>(q+1).factorization 2 - 1
  let J:=L.image j
  let code:=fun q:ℕ=>(oddPart q,j q)
  let f:=fun x:ℕ×ℕ=>invN x.1*(1/2:ℚ)^x.2
  have smooth : ∀u∈U,1<u ∧ ∀r:ℕ,r.Prime → r∣u → r∈S := by
    intro u mu
    obtain ⟨q,mq,rfl⟩:=mem_image.mp mu
    have nz: q+1≠0 := Nat.succ_ne_zero q
    have pos : 0<oddPart q := Nat.ordCompl_pos 2 nz
    refine ⟨by have:=(leaf q mq).2.1; omega,fun r rp dv=>(leaf q mq).2.2 r rp ?_ ?_⟩
    · rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two nz dv
    · exact dv.trans (Nat.ordCompl_dvd (q+1) 2)

  have avoid (u : ℕ) (mu : u∈U) : u∉firstTwo y z := by
    obtain ⟨q,mq,rfl⟩ := mem_image.mp mu
    exact except q mq
  have nolin (u : ℕ) (mu : u∈U) : u∉S := by
    intro ms
    simp only [S,mem_insert,mem_singleton] at ms
    rcases ms with e|e <;> exact avoid u mu (by simp [firstTwo,e])
  have noquad (u : ℕ) (mu : u∈U) (p : ℕ) (mp : p∈S) (t : ℕ) (mt : t∈S) : u≠p*t := by
    intro eq
    apply avoid u mu
    simp only [S,mem_insert,mem_singleton] at mp mt
    rcases mp with h|h <;> rcases mt with k|k <;> simp [firstTwo,eq,h,k,pow_two,mul_comm]
  have hS : ∀p∈S,p.Prime := by simp [S,yp,zp]
  have sy : invN y ≤ 1/25000 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast yl)
  have sz : invN z ≤ 1/25000 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast zl)
  let v := ∑p∈S,invN p
  have vs : v=invN y+invN z := by simp [v,S,ne]
  have vmax : v ≤ 2/25000 := by linarith only [vs,sy,sz]
  have v0 : 0≤v := sum_nonneg (fun p _=>by unfold invN; positivity)
  have vs1 : v<1 := by linarith only [vmax]
  have uv := cubic_parts hS smooth nolin noquad vs1
  change (∑u∈U,invN u) ≤ v^3/(1-v) at uv
  have decode (q:ℕ) (mq:q∈L) : q+1=(2:ℕ)^(j q+1)*oddPart q := by
    have positive:=Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) (leaf q mq).1
    have eq:j q+1=(q+1).factorization 2:=Nat.sub_add_cancel positive
    rw [eq]; exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
  have inject:Set.InjOn code L:=by
    intro q qm r rm same
    have c:=congrArg Prod.fst same
    have i:=congrArg Prod.snd same
    change oddPart q=oddPart r at c
    change j q=j r at i
    have eq:=decode q qm
    rw [c,i,←decode r rm] at eq; omega
  have sub:L.image code⊆U×ˢJ:=by
    intro a ma
    obtain ⟨q,mq,rfl⟩:=mem_image.mp ma
    exact mem_product.mpr ⟨mem_image_of_mem oddPart mq,mem_image_of_mem j mq⟩
  have price (q:ℕ) (mq:q∈L) : w q≤2*f (code q) := by
    have q3 : (3:ℚ)≤q:=by exact_mod_cast lo q mq
    have eq:(q:ℚ)+1=2^(j q+1)*(oddPart q:ℚ):=by exact_mod_cast decode q mq
    have pos:0<(oddPart q:ℚ):=by exact_mod_cast Nat.ordCompl_pos 2 (Nat.succ_ne_zero q)
    have one : f (code q)=2/((q:ℚ)+1) := by
      dsimp only [f,code,invN]
      rw [eq,pow_succ,div_pow,one_pow]
      field_simp
      <;> ring
    rw [one]
    exact (bound q mq).trans (by rw [mul_div_assoc']; apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr; linarith)
  have transfer : (∑q∈L,w q)≤2*((∑u∈U,invN u)*(∑k∈J,(1/2:ℚ)^k)) := by
    calc _ ≤ ∑q∈L,2*f (code q) := sum_le_sum price
         _ = 2*(∑a∈L.image code,f a) := by rw [mul_sum,sum_image inject]
         _ ≤ 2*(∑a∈U×ˢJ,f a) := mul_le_mul_of_nonneg_left
             (sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _=>by dsimp [f,invN]; positivity))
             (by norm_num)
         _ = _ := by rw [sum_product]; simp only [f,←mul_sum,←sum_mul]
  have nonneg : 0 ≤ v^3/(1-v) := div_nonneg (pow_nonneg v0 _) (sub_nonneg.mpr vs1.le)
  have scale := mul_le_mul uv (halves J) (sum_nonneg (fun _ _=>by positivity)) nonneg
  have total : (∑q∈L,w q) ≤ 4*v^3/(1-v) := by
    calc _ ≤ _ := transfer.trans (mul_le_mul_of_nonneg_left scale (by norm_num : (0:ℚ)≤2))
         _ = _ := by ring
  refine ⟨vs ▸ total,total.trans ?_⟩
  apply (div_le_iff₀ (sub_pos.mpr vs1)).mpr
  have cubep := pow_le_pow_left₀ v0 vmax 3
  linarith only [cubep,vmax]

end FermatCubicLeaves

/-! Uniform reciprocal tail beyond two known ordinary primes in addition
to the ten-prime core. Six possible odd parts through degree two use the
cutoff; the remaining part uses the cubic smooth-number estimate. -/
namespace FermatThirteenthTail
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatExterior FermatCubicLeaves
open FermatEleventhPotential (tail)

private theorem five (y z : ℕ) : (firstTwo y z).card ≤ 5 := by
  have h1 := card_insert_le y ({z,y^2,y*z,z^2}:Finset ℕ)
  have h2 := card_insert_le z ({y^2,y*z,z^2}:Finset ℕ)
  have h3 := card_insert_le (y^2) ({y*z,z^2}:Finset ℕ)
  have h4 := card_insert_le (y*z) ({z^2}:Finset ℕ)
  rw [card_singleton] at h4
  unfold firstTwo
  omega

theorem leaves {y z B : ℕ} (ne : y≠z) (yp : y.Prime) (zp : z.Prime)
    (yl : 25000 ≤ y) (zl : 25000 ≤ z) (bp : 0<B) (M U : Finset ℕ)
    (dataM : ∀p∈M,B<p ∧ p%3=1)
    (dataU : ∀p∈U,3 ≤ p ∧ B<p ∧ p%3=1)
    (mers : ∀p∈M,∃j:ℕ,p+1=2^j)
    (leaf : ∀p∈U,2∣p+1 ∧ oddPart p≠1 ∧ ∀t:ℕ,t.Prime → t≠2 → t∣p+1 → t∈({y,z}:Finset ℕ)) :
    (∑p∈M,tail p)+(∑p∈U,tail p) ≤ 16/(B:ℚ)+3/1000000000000 := by
  let A := firstTwo y z
  let T := U.filter (fun p=>oddPart p∈A)
  let R := U\T
  have boundM : (∑p∈M,tail p) ≤ 8/(3*(B:ℚ)) := by
    apply FermatTwelfthSeries.single (y:=1) bp (by decide) (fun p mp=>(dataM p mp).1)
      (fun p mp=>(dataM p mp).2)
    intro p mp
    obtain ⟨i,eq⟩ := mers p mp
    have ip : 0 < i := by
      by_contra! no
      rw [show i=0 by omega,pow_zero] at eq
      have := (dataM p mp).1
      omega
    exact ⟨i,ip,by simpa using eq⟩
  have ti {p : ℕ} (mp : p∈T) : p∈U := (mem_filter.mp mp).1
  have maps (p : ℕ) (mp : p∈T) : oddPart p∈A := (mem_filter.mp mp).2
  have fiber (d : ℕ) (md : d∈A) : (∑p∈T.filter (fun u=>oddPart u=d),tail p) ≤ 8/(3*(B:ℚ)) := by
    have dp : 0<d := by
      simp only [A,firstTwo,mem_insert,mem_singleton] at md
      rcases md with e|e|e|e|e <;> rw [e] <;> positivity
    apply FermatTwelfthSeries.single bp dp (fun p mp=>(dataU p (ti (mem_filter.mp mp).1)).2.1)
      (fun p mp=>(dataU p (ti (mem_filter.mp mp).1)).2.2)
    intro p mp
    obtain ⟨mt,eq⟩ := mem_filter.mp mp
    refine ⟨(p+1).factorization 2,Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p)
      (leaf p (ti mt)).1,?_⟩
    rw [←eq]
    exact (Nat.ordProj_mul_ordCompl_eq_self (p+1) 2).symm
  have small := sum_le_sum fiber
  rw [sum_fiberwise_of_maps_to (g:=oddPart) maps] at small
  have sT : (∑p∈T,tail p) ≤ 5*(8/(3*(B:ℚ))) := by
    calc _ ≤ (A.card:ℚ)*(8/(3*(B:ℚ))) := by simpa using small
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast five y z) (by positivity)
  have ri {p : ℕ} (mp : p∈R) : p∈U := (mem_sdiff.mp mp).1
  have miss (p : ℕ) (mp : p∈R) : oddPart p∉A :=
    fun h=>(mem_sdiff.mp mp).2 (mem_filter.mpr ⟨ri mp,h⟩)
  have sR := (cubic ne yp zp yl zl R (fun p mp=>(dataU p (ri mp)).1)
    (fun p mp=>leaf p (ri mp)) miss (w:=tail) (fun _ _=>le_rfl)).2
  have part := sum_sdiff (f:=tail) (show T⊆U from filter_subset _ _)
  change (∑p∈R,tail p)+(∑p∈T,tail p)=∑p∈U,tail p at part
  linarith only [boundM,sT,sR,part,show (8:ℚ)/(3*B)+5*(8/(3*B))=16/B by ring]

theorem upper {n y z B q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne : y≠z) (yl : 25000 ≤ y) (zl : 25000 ≤ z) (known : core⊆ordinary n {y,z})
    (qm : q∈ordinary n {y,z}) (rm : r∈ordinary n {y,z}) (bp : 0<B)
    (cut : ∀p∈ordinary n {y,z}\insert r (insert q core), B<p) :
    (∑p∈ordinary n {y,z}\insert r (insert q core),1/(p:ℚ)) ≤ 26/(B:ℚ)+3/1000000000000 := by
  let C := insert r (insert q core)
  let X := ordinary n {y,z}\C
  have sub : C⊆ordinary n {y,z} := insert_subset rm (insert_subset qm known)
  obtain ⟨M,U,ms,us,m,l,bound⟩ := FermatTwelfthPaths.sum_paths hn two spec sub bp cut
  have free : (EarlierPairArithmetic.FermatExterior.frontier C).card ≤ 5 := by
    have upper := card_le_card (FermatTwelfthPaths.frontier_insert (insert q core) r)
    have add := card_insert_le r (EarlierPairArithmetic.FermatExterior.frontier (insert q core))
    have prev := FermatTwelfthPaths.four_endpoints q
    change (EarlierPairArithmetic.FermatExterior.frontier (insert r (insert q core))).card ≤ 5
    omega
  have res (p : ℕ) (mp : p∈X) : p%3=1 := FermatEleventhBoundary.residue hn two spec known p
    (mem_sdiff.mpr ⟨(mem_sdiff.mp mp).1,fun h=>(mem_sdiff.mp mp).2 (mem_insert_of_mem (mem_insert_of_mem h))⟩)
  have low (p : ℕ) (mp : p∈X) : 3 ≤ p := by
    obtain ⟨pr,nt⟩ := prime (mem_sdiff.mp mp).1
    have := pr.two_le
    omega
  have leafSum := leaves ne ((spec y).mp (by simp)).1 ((spec z).mp (by simp)).1 yl zl bp M U
    (fun p mp=>⟨cut p (ms mp),res p (ms mp)⟩)
    (fun p mp=>⟨low p (us mp),cut p (us mp),res p (us mp)⟩) m l
  have cap := mul_le_mul_of_nonneg_right (by exact_mod_cast free : ((EarlierPairArithmetic.FermatExterior.frontier C).card:ℚ)≤5)
    (show 0≤2/(B:ℚ) by positivity)
  linarith only [bound,leafSum,cap,show (5:ℚ)*(2/B)+16/B=26/B by ring]

end FermatThirteenthTail

/-! A margin of three parts per billion in the ordinary prefix forces a
thirteenth ordinary prime. The margin is an explicit hypothesis here;
the finite arithmetic certificates establish it for individual templates. -/
namespace FermatThirteenthActual
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior
open FermatBaseInterval (base target)
private theorem comp {p e l:ℕ} (pr:p.Prime) (lo:2≤l) (le:l≤p) (two:2≤e) :
    1+1/(p:ℚ)^e ≤ 1+1/(l:ℚ)^2 := by
  have pp:=pr.pos
  have big:(l:ℕ)^2≤p^e:=(Nat.pow_le_pow_left le 2).trans (Nat.pow_le_pow_right pp two)
  have lq:(0:ℚ)<l:=by exact_mod_cast (show 0<l by omega)
  exact add_le_add_right (one_div_le_one_div_of_le (pow_pos lq 2) (by exact_mod_cast big)) 1


private theorem prefix_product {q r : ℕ} (qout : q∉core) (rout : r∉insert q core) :
    (∏p∈insert r (insert q core),(1+1/(p:ℚ)))=base q r := by
  have core_prod : (∏p∈core,(1+1/(p:ℚ)))=(68719476736/34360432957:ℚ) := by decide +kernel
  rw [prod_insert rout,prod_insert qout,core_prod]
  unfold base
  ring

theorem abundance {n y z q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne : y≠z) (yl : 25000 ≤ y) (zl : 65537 ≤ z) (a48 : 48 ≤ n.factorization 2)
    (known : core⊆ordinary n {y,z}) (qm : q∈ordinary n {y,z}\core)
    (rm : r∈ordinary n {y,z}\insert q core) (margin : base q r ≤ target) :
    1/1000000000 < ∑p∈ordinary n {y,z}\insert r (insert q core),1/(p:ℚ) := by
  by_contra! bad
  let S:Finset ℕ:={y,z}
  let P:=ordinary n S
  let C:=insert r (insert q core)
  let X:=P\C
  let f:=fun p:ℕ=>1/(p:ℚ)
  obtain ⟨yp,_,yd⟩:=(spec y).mp (by simp)
  obtain ⟨zp,_,zd⟩:=(spec z).mp (by simp)
  have ey:=(yp.pow_dvd_iff_le_factorization hn.2.ne').mp yd
  have ez:=(zp.pow_dvd_iff_le_factorization hn.2.ne').mp zd
  have yq:(0:ℚ)<y:=by exact_mod_cast yp.pos
  have zq:(0:ℚ)<z:=by exact_mod_cast zp.pos
  have rep : (shifted n S:ℚ)/(powers n S:ℚ)=
      (1+1/(y:ℚ)^n.factorization y)*(1+1/(z:ℚ)^n.factorization z) := by
    simp only [S,shifted,powers,prod_pair ne,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    field_simp [yq.ne',zq.ne']; ring
  have maxRep : (shifted n S:ℚ)/(powers n S:ℚ) ≤ (1+1/(25000:ℚ)^2)*(1+1/(65537:ℚ)^2) := by
    rw [rep]
    exact mul_le_mul (comp yp (by decide) yl ey) (comp zp (by decide) zl ez) (by positivity) (by positivity)
  have aBound : 1+1/(2:ℚ)^n.factorization 2 ≤ 1+1/(2:ℚ)^48 := by gcongr <;> norm_num
  have prefEq : (∏p∈C,(1+f p))=base q r := prefix_product (mem_sdiff.mp qm).2 (mem_sdiff.mp rm).2
  have sub : C⊆P := insert_subset (mem_sdiff.mp rm).1 (insert_subset (mem_sdiff.mp qm).1 known)
  have full := prod_sdiff (f:=fun p=>1+f p) sub
  change (∏p∈X,(1+f p))*(∏p∈C,(1+f p))=∏p∈P,(1+f p) at full
  have xp : 0≤∏p∈X,(1+f p) := prod_nonneg (fun p _=>by dsimp [f]; positivity)
  have xb := FermatEleventhAbundance.tail_product f X (fun p=>by dsimp [f]; positivity)
  have tail : (∏p∈X,(1+f p)) ≤ 1/(1-1/1000000000) := by
    apply (le_div_iff₀ (by norm_num)).mpr
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left bad 1) xp).trans xb
  have ratio := FermatEleventhAbundance.ratio_formula hn two spec
  change (1+1/(2:ℚ)^n.factorization 2)*((shifted n S:ℚ)/(powers n S:ℚ))*(∏p∈P,(1+f p))=2 at ratio
  rw [←full,prefEq] at ratio
  have bpos : 0≤base q r := by unfold base; positivity
  have lhs :
      (1+1/(2:ℚ)^n.factorization 2)*((shifted n S:ℚ)/(powers n S:ℚ))*
        ((∏p∈X,(1+f p))*base q r) ≤
      (1+1/(2:ℚ)^48)*((1+1/(25000:ℚ)^2)*(1+1/(65537:ℚ)^2))*
        ((1/(1-1/1000000000))*target) := by
    gcongr <;> first | exact aBound | exact maxRep | exact tail | exact margin | positivity
  rw [ratio] at lhs
  have lower : (1+1/(2:ℚ)^48)*((1+1/(25000:ℚ)^2)*(1+1/(65537:ℚ)^2))*
      ((1/(1-1/1000000000))*target)<2 := by decide +kernel
  exact (not_le_of_gt lower) lhs

def cutoff : ℕ := 26100000000

/-- If q and r are the least two primes outside the core, the witness s is
the thirteenth ordinary prime. The proof itself works for any distinct
q,r outside the core satisfying the numerical prefix margin. -/
theorem next_prime {n y z q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne : y≠z) (yl : 25000 ≤ y) (zl : 65537 ≤ z) (a48 : 48 ≤ n.factorization 2)
    (known : core⊆ordinary n {y,z}) (qm : q∈ordinary n {y,z}\core)
    (rm : r∈ordinary n {y,z}\insert q core) (margin : base q r ≤ target) :
    ∃s∈ordinary n {y,z}\insert r (insert q core),s ≤ cutoff ∧
      ∀t∈ordinary n {y,z}\insert r (insert q core),s ≤ t := by
  let X := ordinary n {y,z}\insert r (insert q core)
  have lower := abundance hn two spec ne yl zl a48 known qm rm margin
  have hit : ∃p∈X,p ≤ cutoff := by
    by_contra! miss
    have up := FermatThirteenthTail.upper hn two spec ne yl (by omega) known
      (mem_sdiff.mp qm).1 (mem_sdiff.mp rm).1 (B:=cutoff) (by decide) miss
    have numerical : 26/(cutoff:ℚ)+3/1000000000000 < 1/1000000000 := by decide +kernel
    exact (not_lt_of_gt lower) (up.trans_lt numerical)
  obtain ⟨v,mv,b⟩ := hit
  have ex : X.Nonempty := ⟨v,mv⟩
  let s := X.min' ex
  exact ⟨s,min'_mem _ _,(min'_le X v mv).trans b,fun p mp=>min'_le X p mp⟩

end FermatThirteenthActual

/-! Strict ordinary-prefix abundance. The binary factor consumes strictly
positive abundance in addition to the twelve specified ordinary factors. -/
namespace FermatPrefixStrict
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatBaseInterval
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052 (unitComponentBalance)

theorem below {n q r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (known : core⊆ordinary n S)
    (qm : q∈ordinary n S\core) (rm : r∈ordinary n S\insert q core) : base q r < 2 := by
  let C := insert r (insert q core)
  let F := fun p:ℕ=>1+1/(p:ℚ)^n.factorization p
  have sub : C⊆ordinary n S := insert_subset (mem_sdiff.mp rm).1 (insert_subset (mem_sdiff.mp qm).1 known)
  have twoOut : 2∉C := fun h=>(prime (sub h)).2 rfl
  have every : insert 2 C⊆n.primeFactors := insert_subset
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,hn.2.ne'⟩)
    (fun p mp=>mem_of_mem_erase (mem_filter.mp (sub mp)).1)
  have has (p:ℕ) (mp:p∈ordinary n S) : n.factorization p=1 := by
    obtain ⟨pp,nt⟩ := prime mp
    have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp mp).1))
    have no : ¬2 ≤ n.factorization p := fun h=>(mem_filter.mp mp).2 ((spec p).mpr
      ⟨pp,nt,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have coreEq : (∏p∈core,(1+1/(p:ℚ)))=(68719476736/34360432957:ℚ) := by decide +kernel
  have exactC : (∏p∈C,F p)=base q r := by
    calc _ = ∏p∈C,(1+1/(p:ℚ)) := prod_congr rfl (fun p mp=>by simp [F,has p (sub mp)])
         _ = _ := by
           simp only [C,prod_insert (mem_sdiff.mp rm).2,prod_insert (mem_sdiff.mp qm).2,coreEq,base]
           ring
  have total := prod_le_prod_of_subset_of_one_le (f:=F) every (fun p _=>by dsimp [F]; positivity)
    (fun p _ _=>by
      dsimp [F]
      have h : 0≤1/(p:ℚ)^n.factorization p := by positivity
      linarith only [h])
  rw [prod_insert twoOut,exactC,show (∏p∈n.primeFactors,F p)=2 from unitComponentBalance hn] at total
  have strict : 1 < F 2 := by
    change 1 < 1+1/(2:ℚ)^n.factorization 2
    have h : 0 < 1/(2:ℚ)^n.factorization 2 := by positivity
    linarith only [h]
  have bp : 0 < base q r := by unfold base; positivity
  exact (show base q r < F 2*base q r by simpa only [one_mul] using mul_lt_mul_of_pos_right strict bp).trans_le total

end FermatPrefixStrict

/-! The thirteenth ordinary prime in the two-repeat, ten-core branches. -/
namespace FermatThirteenthComplete
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatBaseInterval

theorem first_three {n y z:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne:y≠z) (yl:25000≤y) (yh:y ≤ maximumY)
    (branch:(z=65537 ∧ 40423≤y) ∨ (167772161≤z ∧ z%3=2))
    (a48:48≤n.factorization 2) (known:core⊆ordinary n {y,z}) :
    ∃q∈ordinary n {y,z}\core,∃r∈ordinary n {y,z}\insert q core,
      ∃s∈ordinary n {y,z}\insert r (insert q core),
        q<r ∧ r<s ∧ q<FermatEleventhActual.cutoff z ∧ r≤FermatTwelfthActual.limit z ∧
        s≤26100000000 ∧ (∀t∈ordinary n {y,z}\core,q≤t) ∧
        (∀t∈ordinary n {y,z}\insert q core,r≤t) ∧
        (∀t∈ordinary n {y,z}\insert r (insert q core),s≤t) := by
  have small:=FermatCoreGap.gap hn spec known
  obtain ⟨q,qm,r,rm,qr,qc,rc,qmin,rmin,row,⟨i,ip,d,dd,eq⟩,_⟩:=
    FermatTwelfthCandidatePair.pair hn two spec ne yl branch a48 known small
  have qp:=(prime (mem_sdiff.mp qm).1).1
  have rp:=(prime (mem_sdiff.mp rm).1).1
  have out:r∈ordinary n {y,z}\core:=mem_sdiff.mpr
    ⟨(mem_sdiff.mp rm).1,fun m=>(mem_sdiff.mp rm).2 (mem_insert_of_mem m)⟩
  have ql:49468≤q:=by by_contra! h; exact (mem_sdiff.mp qm).2 (small q (mem_sdiff.mp qm).1 h)
  have pos:possible y q r:=⟨ql,qr,FermatEleventhBoundary.residue hn two spec known q qm,
    FermatEleventhBoundary.residue hn two spec known r out,((spec y).mp (by simp)).1,qp,rp⟩
  have below:=FermatPrefixStrict.below hn two spec known qm rm
  have margin : base q r≤target:=by
    rcases branch with ⟨h,big⟩|⟨big,_⟩
    · subst z
      simp only [if_true] at dd
      refine FermatBareCover.low big yh ?_ rc pos below row ip dd eq
      change q<177482 at qc
      omega
    · have nz:z≠65537:=by omega
      simp only [nz,if_false] at dd
      have qcap:q≤155383:=by
        simp [FermatEleventhActual.cutoff,nz] at qc
        omega
      have rcap:r≤40000000:=by simpa [FermatTwelfthActual.limit,nz] using rc
      exact FermatBareCover.high yl yh qcap rcap pos below row ip dd eq
  have zl:65537≤z:=by rcases branch with h|h <;> omega
  obtain ⟨s,sm,sc,smin⟩:=FermatThirteenthActual.next_prime hn two spec ne yl zl a48 known qm rm margin
  have sr:s∈ordinary n {y,z}\insert q core:=mem_sdiff.mpr
    ⟨(mem_sdiff.mp sm).1,fun h=>(mem_sdiff.mp sm).2 (mem_insert_of_mem h)⟩
  have neq:s≠r:=by
    rintro rfl
    exact (mem_sdiff.mp sm).2 (mem_insert_self s _)
  have le:=rmin s sr
  exact ⟨q,qm,r,rm,s,sm,qr,by omega,qc,rc,sc,qmin,rmin,smin⟩

end FermatThirteenthComplete
