import K4BinaryLayers

/-! In the short 65537 supplier chain, write the other repeated
prime's exponent as 4h with h odd. The multiplicative order of -y^4
modulo 116917561 divides h and is a multiple of 3733. The window's
15660 modular roots yield 110 candidate primes in the partner range.
Each candidate contradicts the simple-prime budget by following prime
divisors of y^4+1. All primality and modular data are checked here. -/

namespace F64ThirtyOne
open Finset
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
end F64ThirtyOne

/- Lucas certificates for the ordinary successors in the short 65537
path. The lists were found by the independent reviewer. Arithmetic uses
the verifier of @intellicoins1 via F64ThirtyOne. -/
namespace FermatK4PartnerLucas

theorem prime_107641 : Nat.Prime 107641 := by
  apply F64ThirtyOne.prime_certificate 107641 11 [(2,3,107640),(3,2,61125),(5,1,102471),(13,1,103601),(23,1,89334)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_118633 : Nat.Prime 118633 := by
  apply F64ThirtyOne.prime_certificate 118633 5 [(2,3,118632),(3,1,82625),(4943,1,62425)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_134591 : Nat.Prime 134591 := by
  apply F64ThirtyOne.prime_certificate 134591 13 [(2,1,134590),(5,1,21128),(43,1,41155),(313,1,11695)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_139813 : Nat.Prime 139813 := by
  apply F64ThirtyOne.prime_certificate 139813 5 [(2,2,139812),(3,1,34247),(61,1,91558),(191,1,38723)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_177943 : Nat.Prime 177943 := by
  apply F64ThirtyOne.prime_certificate 177943 3 [(2,1,177942),(3,1,160555),(47,1,13526),(631,1,166211)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_203641 : Nat.Prime 203641 := by
  apply F64ThirtyOne.prime_certificate 203641 19 [(2,3,203640),(3,1,3524),(5,1,125753),(1697,1,109186)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_256121 : Nat.Prime 256121 := by
  apply F64ThirtyOne.prime_certificate 256121 3 [(2,3,256120),(5,1,176278),(19,1,85036),(337,1,122990)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_269183 : Nat.Prime 269183 := by
  apply F64ThirtyOne.prime_certificate 269183 5 [(2,1,269182),(134591,1,25)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl
  · norm_num1
  · exact prime_134591

theorem prime_299099 : Nat.Prime 299099 := by
  apply F64ThirtyOne.prime_certificate 299099 2 [(2,1,299098),(17,1,127589),(19,1,13058),(463,1,266108)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_538367 : Nat.Prime 538367 := by
  apply F64ThirtyOne.prime_certificate 538367 5 [(2,1,538366),(269183,1,25)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl
  · norm_num1
  · exact prime_269183

theorem prime_873073 : Nat.Prime 873073 := by
  apply F64ThirtyOne.prime_certificate 873073 7 [(2,4,873072),(3,3,383041),(43,1,668373),(47,1,489229)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_1121093 : Nat.Prime 1121093 := by
  apply F64ThirtyOne.prime_certificate 1121093 2 [(2,2,1121092),(7,1,918269),(40039,1,494229)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_1136897 : Nat.Prime 1136897 := by
  apply F64ThirtyOne.prime_certificate 1136897 3 [(2,8,1136896),(4441,1,239838)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl
  · norm_num1
  · norm_num1

theorem prime_1580633 : Nat.Prime 1580633 := by
  apply F64ThirtyOne.prime_certificate 1580633 3 [(2,3,1580632),(41,1,1289012),(61,1,515109),(79,1,1091460)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_1716343 : Nat.Prime 1716343 := by
  apply F64ThirtyOne.prime_certificate 1716343 17 [(2,1,1716342),(3,1,1048803),(41,1,943585),(6977,1,890450)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_1854313 : Nat.Prime 1854313 := by
  apply F64ThirtyOne.prime_certificate 1854313 7 [(2,3,1854312),(3,1,575429),(77263,1,129729)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_1984361 : Nat.Prime 1984361 := by
  apply F64ThirtyOne.prime_certificate 1984361 6 [(2,3,1984360),(5,1,1508687),(7,1,1396062),(19,1,121615),(373,1,837217)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_2025281 : Nat.Prime 2025281 := by
  apply F64ThirtyOne.prime_certificate 2025281 6 [(2,6,2025280),(5,1,1414118),(6329,1,1513226)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_3665539 : Nat.Prime 3665539 := by
  apply F64ThirtyOne.prime_certificate 3665539 2 [(2,1,3665538),(3,2,1659026),(203641,1,262144)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · exact prime_203641

theorem prime_3666529 : Nat.Prime 3666529 := by
  apply F64ThirtyOne.prime_certificate 3666529 7 [(2,5,3666528),(3,2,2695625),(29,1,1962392),(439,1,1127869)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_4606577 : Nat.Prime 4606577 := by
  apply F64ThirtyOne.prime_certificate 4606577 3 [(2,4,4606576),(13,1,3740924),(22147,1,1896689)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_4647101 : Nat.Prime 4647101 := by
  apply F64ThirtyOne.prime_certificate 4647101 2 [(2,2,4647100),(5,2,3747259),(46471,1,1793858)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_9571169 : Nat.Prime 9571169 := by
  apply F64ThirtyOne.prime_certificate 9571169 3 [(2,5,9571168),(299099,1,6158635)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl
  · norm_num1
  · exact prime_299099

theorem prime_12452441 : Nat.Prime 12452441 := by
  apply F64ThirtyOne.prime_certificate 12452441 3 [(2,3,12452440),(5,1,6382947),(7,1,8827),(11,1,5307375),(13,1,7702257),(311,1,5843484)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_23432329 : Nat.Prime 23432329 := by
  apply F64ThirtyOne.prime_certificate 23432329 11 [(2,3,23432328),(3,4,12603620),(36161,1,21647326)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_28144873 : Nat.Prime 28144873 := by
  apply F64ThirtyOne.prime_certificate 28144873 35 [(2,3,28144872),(3,2,22381590),(7,1,15849637),(55843,1,1567258)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_58943513 : Nat.Prime 58943513 := by
  apply F64ThirtyOne.prime_certificate 58943513 3 [(2,3,58943512),(113,1,39126977),(65203,1,54913166)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_64272853 : Nat.Prime 64272853 := by
  apply F64ThirtyOne.prime_certificate 64272853 5 [(2,2,64272852),(3,4,57698781),(7,1,57231533),(17,1,35520885),(1667,1,26038061)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_87640081 : Nat.Prime 87640081 := by
  apply F64ThirtyOne.prime_certificate 87640081 23 [(2,4,87640080),(3,1,60630294),(5,1,51346107),(11,1,55767973),(89,1,67525343),(373,1,28612235)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_99619529 : Nat.Prime 99619529 := by
  apply F64ThirtyOne.prime_certificate 99619529 3 [(2,3,99619528),(12452441,1,6561)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl
  · norm_num1
  · exact prime_12452441

theorem prime_100665361 : Nat.Prime 100665361 := by
  apply F64ThirtyOne.prime_certificate 100665361 21 [(2,4,100665360),(3,2,12182043),(5,1,14244790),(139813,1,27644984)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_139813

theorem prime_116917561 : Nat.Prime 116917561 := by
  apply F64ThirtyOne.prime_certificate 116917561 14 [(2,3,116917560),(3,3,9659427),(5,1,48343591),(29,1,12854002),(3733,1,39588829)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_123576697 : Nat.Prime 123576697 := by
  apply F64ThirtyOne.prime_certificate 123576697 5 [(2,3,123576696),(3,2,18306569),(1716343,1,112066419)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · exact prime_1716343

theorem prime_140927789 : Nat.Prime 140927789 := by
  apply F64ThirtyOne.prime_certificate 140927789 10 [(2,2,140927788),(19,1,28101430),(1854313,1,113637152)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · exact prime_1854313

theorem prime_176589839 : Nat.Prime 176589839 := by
  apply F64ThirtyOne.prime_certificate 176589839 17 [(2,1,176589838),(19,1,175344385),(4647101,1,172858629)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · exact prime_4647101

theorem prime_240256217 : Nat.Prime 240256217 := by
  apply F64ThirtyOne.prime_certificate 240256217 3 [(2,3,240256216),(19,1,196466309),(1580633,1,81845524)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · exact prime_1580633

theorem prime_253996913 : Nat.Prime 253996913 := by
  apply F64ThirtyOne.prime_certificate 253996913 3 [(2,4,253996912),(13,1,93988607),(23,1,36376712),(53093,1,172206952)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_771274237 : Nat.Prime 771274237 := by
  apply F64ThirtyOne.prime_certificate 771274237 6 [(2,2,771274236),(3,1,105624989),(64272853,1,634233862)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · exact prime_64272853

theorem prime_1003598521 : Nat.Prime 1003598521 := by
  apply F64ThirtyOne.prime_certificate 1003598521 23 [(2,3,1003598520),(3,1,791445165),(5,1,647150844),(47,1,545527643),(177943,1,161864553)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_177943

theorem prime_1432372177 : Nat.Prime 1432372177 := by
  apply F64ThirtyOne.prime_certificate 1432372177 7 [(2,4,1432372176),(3,2,986561925),(29,1,701046366),(71,1,756123662),(4831,1,934225591)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_7046575271 : Nat.Prime 7046575271 := by
  apply F64ThirtyOne.prime_certificate 7046575271 7 [(2,1,7046575270),(5,1,1662021789),(7,1,3267406897),(100665361,1,3630270302)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_100665361

theorem prime_18035737073 : Nat.Prime 18035737073 := by
  apply F64ThirtyOne.prime_certificate 18035737073 3 [(2,4,18035737072),(29,1,9752189669),(4243,1,15458910411),(9161,1,8750098810)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_127014132841 : Nat.Prime 127014132841 := by
  apply F64ThirtyOne.prime_certificate 127014132841 11 [(2,3,127014132840),(3,1,108170499201),(5,1,41676634483),(7,2,14646765179),(19,1,75074096300),(1136897,1,96219440797)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_1136897

theorem prime_197446204673 : Nat.Prime 197446204673 := by
  apply F64ThirtyOne.prime_certificate 197446204673 3 [(2,8,197446204672),(771274237,1,150208932406)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl
  · norm_num1
  · exact prime_771274237

theorem prime_3819706793057 : Nat.Prime 3819706793057 := by
  apply F64ThirtyOne.prime_certificate 3819706793057 3 [(2,5,3819706793056),(7,1,1902002816706),(11,2,1248760114589),(140927789,1,3082037137407)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_140927789

theorem prime_24609470891648545801 : Nat.Prime 24609470891648545801 := by
  apply F64ThirtyOne.prime_certificate 24609470891648545801 11 [(2,3,24609470891648545800),(3,2,19239957432697864963),(5,2,16076607681224213495),(107641,1,8915507041460830388),(127014132841,1,15502839025283251696)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_107641
  · exact prime_127014132841

theorem prime_63419995800065672857 : Nat.Prime 63419995800065672857 := by
  apply F64ThirtyOne.prime_certificate 63419995800065672857 10 [(2,3,63419995800065672856),(3,2,33916400061405921873),(11,1,28386393842970002125),(53,1,43646480064315839908),(149,1,14667495129735656270),(1439,1,38787035034877772483),(7046575271,1,4048985532596339904)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_7046575271

theorem prime_13599212405673532605841 : Nat.Prime 13599212405673532605841 := by
  apply F64ThirtyOne.prime_certificate 13599212405673532605841 7 [(2,4,13599212405673532605840),(3,2,10275355729868662057813),(5,1,6077025021570675266094),(538367,1,147236912272952712523),(3665539,1,7505254719644771827336),(9571169,1,9883395401995341900333)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_538367
  · exact prime_3665539
  · exact prime_9571169

theorem prime_23434030198308864741896281 : Nat.Prime 23434030198308864741896281 := by
  apply F64ThirtyOne.prime_certificate 23434030198308864741896281 7 [(2,3,23434030198308864741896280),(3,1,17784816304573295036343916),(5,1,2183000797822249810621145),(17,1,16957430641509826931191399),(19,1,5616064691631975107196974),(37,1,10328192218646936404235425),(47,1,13846278417947400335376046),(71,1,13219963079124592398295253),(83,1,4029295844211392730087844),(293,1,4174075849879319825147090),(373,1,2067466774613032023939126),(8677,1,9123973177115777669444781),(62213,1,11879496158845543701276377)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem prime_661681748546517254510747521 : Nat.Prime 661681748546517254510747521 := by
  apply F64ThirtyOne.prime_certificate 661681748546517254510747521 19 [(2,7,661681748546517254510747520),(3,4,510101128549453020698255207),(5,1,64206289778741956349683436),(7,1,447133715824268342566440527),(13,1,372341959059353815495294487),(31,1,310150758022030642147475940),(53,2,136877571817564594006711930),(1201,1,524002576490576596045504380),(13463,1,210220839800941012071608169),(99619529,1,527958406538394042119360701)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_99619529

theorem prime_1445806748319121783128816001 : Nat.Prime 1445806748319121783128816001 := by
  apply F64ThirtyOne.prime_certificate 1445806748319121783128816001 14 [(2,7,1445806748319121783128816000),(3,2,1243616472500070650663450880),(5,3,711879558186275262159227017),(29,1,470821651925418276615939421),(53,1,572836294885354076549350849),(439,1,56328957003916436784018077),(881,1,1251114935107631678859565600),(3666529,1,1098451036968656026544022141),(4606577,1,306865406383388857177430631)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_3666529
  · exact prime_4606577

theorem prime_1588786132520167226257513201 : Nat.Prime 1588786132520167226257513201 := by
  apply F64ThirtyOne.prime_certificate 1588786132520167226257513201 7 [(2,4,1588786132520167226257513200),(3,1,1099695894781679195664305752),(5,2,1011477404079362542517150209),(13,2,853087987600651171277881193),(41,1,899790816429976619314331170),(97,1,1581568313052668500602785897),(229,1,8804091951956182806053962),(307,1,1172015987349808380132810103),(977,1,362077263140346464990272320),(1019,1,1546999125000178507784228613),(28144873,1,505830238481205550347307905)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_28144873

theorem prime_5269341999744588420435960961 : Nat.Prime 5269341999744588420435960961 := by
  apply F64ThirtyOne.prime_certificate 5269341999744588420435960961 21 [(2,7,5269341999744588420435960960),(3,1,4942640428460366337271116591),(5,1,218544131741365658901295394),(11,1,1743242428757868845312940637),(17,1,1307846936006617028810338977),(53,1,3097952647195758934323052366),(113,1,5122513317083175862052324598),(193,1,2851757391678695573886693749),(467,1,1835898336928308382550659883),(27091,1,1174625516991285973505818875),(1003598521,1,2077653339310295287138676715)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_1003598521

theorem prime_7898350694277125530015263841 : Nat.Prime 7898350694277125530015263841 := by
  apply F64ThirtyOne.prime_certificate 7898350694277125530015263841 11 [(2,5,7898350694277125530015263840),(3,1,5215881205804223725718507060),(5,1,2001815445018654825326763698),(73,1,5003320421258422322461417969),(311,1,1087779419711531148780989802),(601,1,5468662438703197645661045622),(751,1,3139087066669239953426264625),(1121093,1,6003830298828693996357507556),(1432372177,1,5446563776885738025308863838)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_1121093
  · exact prime_1432372177

end FermatK4PartnerLucas

/- All partners of the 116917561 source with exponent 4h, 3733∤h,
are contained in the 110-entry list below. For each odd exponent in
the cyclic subgroup of order 31320, the program checks the two
intervals and that a surviving residue prime to the trial factors is
listed. Each block advances by multiplication only. -/
namespace FermatK4PartnerWindow
private abbrev P : ℕ := 116917561
private abbrev g : ZMod P := ((59226386 : ℕ) : ZMod P)
private abbrev step : ZMod P := 41384361
def choices0 : List ℕ := [6031423,5247391,13141267,590171,10597693,2616491,10585279,5084969,10914031,5923051]
def choices1 : List ℕ := [4443941,60607,4811371,4526611,4325791,9882391,2659073,7489607,5130571,12824599]
def choices2 : List ℕ := [11208031,9268159,11063287,6376121,13791859,11272627,6932377,8155451,5391977,1353383]
def choices3 : List ℕ := [2861977,3698117,5217203,13226611,6173459,7333057,12405343,3370253,13144861,2514119]
def choices4 : List ℕ := [16684963,8197093,8459917,1114297,4240069,584923,8336771,9706399,608177,15820351]
def choices5 : List ℕ := [6929147,4385123,927137,8803189,10132033,7302931,2019133,2573561,2522761,6610411]
def choices6 : List ℕ := [3977069,4709197,6684971,3767017,382001,7507993,1198819,7336829,2460959,1174141]
def choices7 : List ℕ := [4059037,14333497,5479673,7696849,10032541,10956817,15585001,6805471,11210929,2968261]
def choices8 : List ℕ := [3396661,7008887,13547047,6279257,2268977,9326419,12356959,16928173,5666789,15110413]
def choices9 : List ℕ := [13939381,2354503,9592129,1564573,5883919,12916159,7717891,877577,11026987,13933207]
def choices10 : List ℕ := [589993,7848689,3357217,10391677,1922233,14953891,4940629,11782453,4485967,5790887]
def choices := choices0 ++ choices1 ++ choices2 ++ choices3 ++ choices4 ++ choices5 ++ choices6 ++ choices7 ++ choices8 ++ choices9 ++ choices10
private def witnesses : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,89,97,103,107,109,113,127,131,137,149,151,157,163,167,173,179,181,197,199,229,239,241,263,271,277,283,313,331,337,379,421,431,457,463,487,491,563,569,571,601,659,673,691,701,719,733,757,857,919,953,971,1021,1049,1061,1069,1117,1163,1181,1307,1847,2311,2351,2477]
private abbrev mask : ℕ := 675925148103048286994365206210188648889294274239034401105022409743011107210851169310561500697482992017712310737734554366188998167026372611382418501672410265668497885446161341450362618744186137830
private def accepted (y : ℕ) : Bool := decide
  (25000 ≤ y → y<17000000 → (y%3=2 → y<8500000) → Nat.Coprime y mask → y∈choices)

private def scan (s : ZMod P) : ℕ → Bool
  | 0 => true
  | k+1 => accepted s.val && scan (s*step) k

private theorem scan_sound {k : ℕ} (s : ZMod P) (cover : scan s k=true)
    (i : ℕ) (within : i<k) : accepted ((s*step^i).val)=true := by
  induction k generalizing s i with
  | zero => omega
  | succ k ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp cover
    cases i with
    | zero => simpa only [pow_zero,mul_one] using first
    | succ i =>
      have ok := ih (s*step) rest i (by omega)
      simpa only [pow_succ',mul_assoc] using ok

private def lengthAt (b : ℕ) := min 64 (15660-64*b)
private def check (a : ℕ) : Prop := ∀j:Fin 16,let b:=16*a+j.val
  scan (g*(step^64)^b) (lengthAt b)=true
private instance (a : ℕ) : Decidable (check a) := by unfold check; infer_instance

private theorem row0 : check 0 := by decide +kernel
private theorem row1 : check 1 := by decide +kernel
private theorem row2 : check 2 := by decide +kernel
private theorem row3 : check 3 := by decide +kernel
private theorem row4 : check 4 := by decide +kernel
private theorem row5 : check 5 := by decide +kernel
private theorem row6 : check 6 := by decide +kernel
private theorem row7 : check 7 := by decide +kernel
private theorem row8 : check 8 := by decide +kernel
private theorem row9 : check 9 := by decide +kernel
private theorem row10 : check 10 := by decide +kernel
private theorem row11 : check 11 := by decide +kernel
private theorem row12 : check 12 := by decide +kernel
private theorem row13 : check 13 := by decide +kernel
private theorem row14 : check 14 := by decide +kernel
private theorem row15 : check 15 := by decide +kernel

private theorem covers (i : ℕ) (hi : i<15660) : accepted ((g*step^i).val)=true := by
  have table (k : Fin 16) : check k.val := by
    fin_cases k
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
  let b := i/64
  let a : Fin 16 := ⟨b/16,by dsimp [b]; omega⟩
  let j : Fin 16 := ⟨b%16,Nat.mod_lt _ (by decide)⟩
  have eq : 16*a.val+j.val=b := by dsimp only [a,j]; omega
  have row := table a j
  dsimp only at row
  rw [eq] at row
  have len : i%64<lengthAt b := by dsimp [lengthAt,b]; omega
  have ok := scan_sound _ row (i%64) len
  have form : 64*b+i%64=i := by dsimp only [b]; omega
  rw [←pow_mul,mul_assoc,←pow_add,form] at ok
  exact ok

private theorem stepEq : g^2=step := by decide +kernel

private theorem eval31320 : g^31320=((1:ℕ):ZMod P) :=
  F64ThirtyOne.eval_power (m:=P) (e:=31320) (a:=59226386) (v:=1) (by decide +kernel)

private theorem eval15660 : g^15660=((116917560:ℕ):ZMod P) :=
  F64ThirtyOne.eval_power (m:=P) (e:=15660) (a:=59226386) (v:=116917560) (by decide +kernel)

private theorem eval10440 : g^10440=((9659427:ℕ):ZMod P) :=
  F64ThirtyOne.eval_power (m:=P) (e:=10440) (a:=59226386) (v:=9659427) (by decide +kernel)

private theorem eval6264 : g^6264=((48343591:ℕ):ZMod P) :=
  F64ThirtyOne.eval_power (m:=P) (e:=6264) (a:=59226386) (v:=48343591) (by decide +kernel)

private theorem eval1080 : g^1080=((12854002:ℕ):ZMod P) :=
  F64ThirtyOne.eval_power (m:=P) (e:=1080) (a:=59226386) (v:=12854002) (by decide +kernel)

private theorem primitive : IsPrimitiveRoot g 31320 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by simpa only [Nat.cast_one] using eval31320)
  intro s ps ds
  have mem : s∈[2,2,2,3,3,3,5,29] := by
    have dv : s∣([2,2,2,3,3,3,5,29]:List ℕ).prod := ds
    obtain ⟨r,mr,dr⟩ := (Prime.dvd_prod_iff ps.prime).mp dv
    have rp := (by decide : ∀r∈([2,2,2,3,3,3,5,29]:List ℕ),r.Prime) r mr
    exact ((Nat.prime_dvd_prime_iff_eq ps rp).mp dr).symm ▸ mr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change g^15660≠1
    rw [eval15660]; decide +kernel
  · change g^15660≠1
    rw [eval15660]; decide +kernel
  · change g^15660≠1
    rw [eval15660]; decide +kernel
  · change g^10440≠1
    rw [eval10440]; decide +kernel
  · change g^10440≠1
    rw [eval10440]; decide +kernel
  · change g^10440≠1
    rw [eval10440]; decide +kernel
  · change g^6264≠1
    rw [eval6264]; decide +kernel
  · change g^1080≠1
    rw [eval1080]; decide +kernel

private theorem one_ne_neg : (1:ZMod P)≠ -1 := by decide +kernel

private theorem prime3733 : Nat.Prime 3733 := by norm_num1

theorem candidates {y h : ℕ} (target : Nat.Prime P) (py : y.Prime)
    (yl : 25000 ≤ y) (yu : y<17000000) (ym : y%3=2 → y<8500000)
    (oh : Odd h) (hit : P∣1+y^(4*h)) (no3733 : ¬3733∣h) : y∈choices := by
  let _ : Fact P.Prime := ⟨target⟩
  have zero := (ZMod.natCast_eq_zero_iff (1+y^(4*h)) P).mpr hit
  push_cast at zero
  let x := -(y:ZMod P)^4
  have rt : x^h=1 := by
    dsimp only [x]
    rw [oh.neg_pow,←pow_mul]
    linear_combination -zero
  have nz : x≠0 := by intro eq; rw [eq,zero_pow oh.pos.ne'] at rt; exact zero_ne_one rt
  have dh : orderOf x∣h := orderOf_dvd_of_pow_eq_one rt
  have group : orderOf x∣3915*(8*3733) := ZMod.orderOf_dvd_card_sub_one nz
  have hh : h.Coprime (8*3733) := (Nat.prime_two.coprime_pow_of_not_dvd (m:=3) oh.not_two_dvd_nat).mul_right
    ((prime3733.coprime_iff_not_dvd.mpr no3733).symm)
  have shortPeriod : orderOf x∣3915 := (hh.of_dvd_left dh).dvd_of_dvd_mul_right group
  have root : x^3915=1 := orderOf_dvd_iff_pow_eq_one.mp shortPeriod
  have neg : (y:ZMod P)^15660 = -1 := by
    dsimp only [x] at root
    rw [(by decide : Odd 3915).neg_pow,←pow_mul] at root
    change -((y:ZMod P)^15660)=1 at root
    linear_combination -root
  have all : (y:ZMod P)^31320=1 := by
    rw [show (31320:ℕ)=15660*2 by decide,pow_mul,neg]; norm_num
  obtain ⟨j,jb,eq⟩ := primitive.eq_pow_of_pow_eq_one all
  have od : Odd j := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    have form : j=2*k := by omega
    rw [←eq,form,←pow_mul] at neg
    rw [show 2*k*15660=31320*k by omega,pow_mul,primitive.pow_eq_one,one_pow] at neg
    exact one_ne_neg neg
  obtain ⟨i,hi⟩ := od
  have jf : j=2*i+1 := by omega
  have point : g*step^i=(y:ZMod P) := by
    rw [←eq,jf,pow_succ,pow_mul,stepEq,mul_comm]
  have ok := covers i (by omega)
  rw [point,ZMod.val_natCast,Nat.mod_eq_of_lt (show y<P by dsimp [P]; omega)] at ok
  have cop : Nat.Coprime y mask := by
    rw [show mask=witnesses.prod by decide +kernel]
    apply py.coprime_iff_not_dvd.mpr
    intro dv
    obtain ⟨r,rw,dr⟩ := (Prime.dvd_prod_iff py.prime).mp dv
    have rr := (by decide : ∀r∈witnesses,0<r ∧ r<25000) r rw
    have := Nat.le_of_dvd rr.1 dr
    omega
  exact (of_decide_eq_true ok) yl yu ym cop

end FermatK4PartnerWindow

/- Ordinary-prime successor certificates for the 110 quartic suppliers
in the 116917561 residue window. Each certificate propagates a factor
of y^4+1 through at most two ordinary successors. The terminal prime
violates the ordinary gap, the ordinary 1 mod 3 rule, or the unique
source of one of the fixed core primes. The independent reviewer found
the paths by factoring; only the displayed divisors enter the proof. -/
namespace FermatK4PartnerPaths
open FermatBand7933 FermatK4PartnerWindow

structure Rules (y : ℕ) (O : ℕ → Prop) : Prop where
  start : ∀q:ℕ,q.Prime → q≠2 → q≠65537 → q≠y → q∣y^4+1 → O q
  follow : ∀a q:ℕ,O a → q.Prime → q≠2 → q≠65537 → q≠y → q∣a+1 → O q
  gap : ∀q:ℕ,O q → q<49468 → q∉core → False
  residue : ∀q:ℕ,O q → 49468 ≤ q → q%3≠1 → False
  spent : ∀a w q:ℕ,O a → w∈core → q∈core → q∣w+1 → q∣a+1 → a≠w → False

private theorem fail_6031423 {O : ℕ→Prop} (s : Rules 6031423 O) : False := by
  have r0 := s.start 661681748546517254510747521 FermatK4PartnerLucas.prime_661681748546517254510747521 (by decide) (by decide) (by decide) (by decide +kernel)
  have r1 := s.follow 661681748546517254510747521 69859 r0 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.spent 69859 19 5 r1 (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

private theorem fail_5247391 {O : ℕ→Prop} (s : Rules 5247391 O) : False := by
  have r0 := s.start 24609470891648545801 FermatK4PartnerLucas.prime_24609470891648545801 (by decide) (by decide) (by decide) (by decide +kernel)
  have r1 := s.follow 24609470891648545801 701 r0 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 701 r1 (by decide) (by decide)

private theorem fail_13141267 {O : ℕ→Prop} (s : Rules 13141267 O) : False := by
  have r0 := s.start 2857 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 2857 r0 (by decide) (by decide)

private theorem fail_590171 {O : ℕ→Prop} (s : Rules 590171 O) : False := by
  have r0 := s.start 89 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 89 r0 (by decide) (by decide)

private theorem fail_10597693 {O : ℕ→Prop} (s : Rules 10597693 O) : False := by
  have r0 := s.start 23432329 FermatK4PartnerLucas.prime_23432329 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.spent 23432329 19 5 r0 (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

private theorem fail_2616491 {O : ℕ→Prop} (s : Rules 2616491 O) : False := by
  have r0 := s.start 23434030198308864741896281 FermatK4PartnerLucas.prime_23434030198308864741896281 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.spent 23434030198308864741896281 223 7 r0 (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

private theorem fail_10585279 {O : ℕ→Prop} (s : Rules 10585279 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_5084969 {O : ℕ→Prop} (s : Rules 5084969 O) : False := by
  have r0 := s.start 253996913 FermatK4PartnerLucas.prime_253996913 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.residue 253996913 r0 (by decide) (by decide)

private theorem fail_10914031 {O : ℕ→Prop} (s : Rules 10914031 O) : False := by
  have r0 := s.start 6481 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 6481 r0 (by decide) (by decide)

private theorem fail_5923051 {O : ℕ→Prop} (s : Rules 5923051 O) : False := by
  have r0 := s.start 41 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 41 r0 (by decide) (by decide)

private theorem fail_4443941 {O : ℕ→Prop} (s : Rules 4443941 O) : False := by
  have r0 := s.start 881 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 881 r0 (by decide) (by decide)

private theorem fail_60607 {O : ℕ→Prop} (s : Rules 60607 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_4811371 {O : ℕ→Prop} (s : Rules 4811371 O) : False := by
  have r0 := s.start 281 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 281 r0 (by decide) (by decide)

private theorem fail_4526611 {O : ℕ→Prop} (s : Rules 4526611 O) : False := by
  have r0 := s.start 313 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 313 r0 (by decide) (by decide)

private theorem fail_4325791 {O : ℕ→Prop} (s : Rules 4325791 O) : False := by
  have r0 := s.start 641 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 641 r0 (by decide) (by decide)

private theorem fail_9882391 {O : ℕ→Prop} (s : Rules 9882391 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_2659073 {O : ℕ→Prop} (s : Rules 2659073 O) : False := by
  have r0 := s.start 63419995800065672857 FermatK4PartnerLucas.prime_63419995800065672857 (by decide) (by decide) (by decide) (by decide +kernel)
  have r1 := s.follow 63419995800065672857 176589839 r0 FermatK4PartnerLucas.prime_176589839 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.residue 176589839 r1 (by decide) (by decide)

private theorem fail_7489607 {O : ℕ→Prop} (s : Rules 7489607 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_5130571 {O : ℕ→Prop} (s : Rules 5130571 O) : False := by
  have r0 := s.start 89 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 89 r0 (by decide) (by decide)

private theorem fail_12824599 {O : ℕ→Prop} (s : Rules 12824599 O) : False := by
  have r0 := s.start 13599212405673532605841 FermatK4PartnerLucas.prime_13599212405673532605841 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.spent 13599212405673532605841 223 7 r0 (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

private theorem fail_11208031 {O : ℕ→Prop} (s : Rules 11208031 O) : False := by
  have r0 := s.start 257 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 257 r0 (by decide) (by decide)

private theorem fail_9268159 {O : ℕ→Prop} (s : Rules 9268159 O) : False := by
  have r0 := s.start 41 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 41 r0 (by decide) (by decide)

private theorem fail_11063287 {O : ℕ→Prop} (s : Rules 11063287 O) : False := by
  have r0 := s.start 401 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 401 r0 (by decide) (by decide)

private theorem fail_6376121 {O : ℕ→Prop} (s : Rules 6376121 O) : False := by
  have r0 := s.start 16729 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 16729 r0 (by decide) (by decide)

private theorem fail_13791859 {O : ℕ→Prop} (s : Rules 13791859 O) : False := by
  have r0 := s.start 47777 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 47777 r0 (by decide) (by decide)

private theorem fail_11272627 {O : ℕ→Prop} (s : Rules 11272627 O) : False := by
  have r0 := s.start 857 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 857 r0 (by decide) (by decide)

private theorem fail_6932377 {O : ℕ→Prop} (s : Rules 6932377 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_8155451 {O : ℕ→Prop} (s : Rules 8155451 O) : False := by
  have r0 := s.start 193 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 193 r0 (by decide) (by decide)

private theorem fail_5391977 {O : ℕ→Prop} (s : Rules 5391977 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_1353383 {O : ℕ→Prop} (s : Rules 1353383 O) : False := by
  have r0 := s.start 41 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 41 r0 (by decide) (by decide)

private theorem fail_2861977 {O : ℕ→Prop} (s : Rules 2861977 O) : False := by
  have r0 := s.start 7817 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 7817 r0 (by decide) (by decide)

private theorem fail_3698117 {O : ℕ→Prop} (s : Rules 3698117 O) : False := by
  have r0 := s.start 73 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 73 r0 (by decide) (by decide)

private theorem fail_5217203 {O : ℕ→Prop} (s : Rules 5217203 O) : False := by
  have r0 := s.start 4801 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 4801 r0 (by decide) (by decide)

private theorem fail_13226611 {O : ℕ→Prop} (s : Rules 13226611 O) : False := by
  have r0 := s.start 9721 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 9721 r0 (by decide) (by decide)

private theorem fail_6173459 {O : ℕ→Prop} (s : Rules 6173459 O) : False := by
  have r0 := s.start 1721 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 1721 r0 (by decide) (by decide)

private theorem fail_7333057 {O : ℕ→Prop} (s : Rules 7333057 O) : False := by
  have r0 := s.start 1445806748319121783128816001 FermatK4PartnerLucas.prime_1445806748319121783128816001 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.spent 1445806748319121783128816001 223 7 r0 (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

private theorem fail_12405343 {O : ℕ→Prop} (s : Rules 12405343 O) : False := by
  have r0 := s.start 41 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 41 r0 (by decide) (by decide)

private theorem fail_3370253 {O : ℕ→Prop} (s : Rules 3370253 O) : False := by
  have r0 := s.start 35281 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 35281 r0 (by decide) (by decide)

private theorem fail_13144861 {O : ℕ→Prop} (s : Rules 13144861 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_2514119 {O : ℕ→Prop} (s : Rules 2514119 O) : False := by
  have r0 := s.start 113 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 113 r0 (by decide) (by decide)

private theorem fail_16684963 {O : ℕ→Prop} (s : Rules 16684963 O) : False := by
  have r0 := s.start 73 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 73 r0 (by decide) (by decide)

private theorem fail_8197093 {O : ℕ→Prop} (s : Rules 8197093 O) : False := by
  have r0 := s.start 8753 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 8753 r0 (by decide) (by decide)

private theorem fail_8459917 {O : ℕ→Prop} (s : Rules 8459917 O) : False := by
  have r0 := s.start 50273 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.residue 50273 r0 (by decide) (by decide)

private theorem fail_1114297 {O : ℕ→Prop} (s : Rules 1114297 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_4240069 {O : ℕ→Prop} (s : Rules 4240069 O) : False := by
  have r0 := s.start 73 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 73 r0 (by decide) (by decide)

private theorem fail_584923 {O : ℕ→Prop} (s : Rules 584923 O) : False := by
  have r0 := s.start 3769 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 3769 r0 (by decide) (by decide)

private theorem fail_8336771 {O : ℕ→Prop} (s : Rules 8336771 O) : False := by
  have r0 := s.start 89 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 89 r0 (by decide) (by decide)

private theorem fail_9706399 {O : ℕ→Prop} (s : Rules 9706399 O) : False := by
  have r0 := s.start 193 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 193 r0 (by decide) (by decide)

private theorem fail_608177 {O : ℕ→Prop} (s : Rules 608177 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_15820351 {O : ℕ→Prop} (s : Rules 15820351 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_6929147 {O : ℕ→Prop} (s : Rules 6929147 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_4385123 {O : ℕ→Prop} (s : Rules 4385123 O) : False := by
  have r0 := s.start 873073 FermatK4PartnerLucas.prime_873073 (by decide) (by decide) (by decide) (by decide +kernel)
  have r1 := s.follow 873073 29 r0 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 29 r1 (by decide) (by decide)

private theorem fail_927137 {O : ℕ→Prop} (s : Rules 927137 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_8803189 {O : ℕ→Prop} (s : Rules 8803189 O) : False := by
  have r0 := s.start 41 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 41 r0 (by decide) (by decide)

private theorem fail_10132033 {O : ℕ→Prop} (s : Rules 10132033 O) : False := by
  have r0 := s.start 5269341999744588420435960961 FermatK4PartnerLucas.prime_5269341999744588420435960961 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.spent 5269341999744588420435960961 607 19 r0 (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

private theorem fail_7302931 {O : ℕ→Prop} (s : Rules 7302931 O) : False := by
  have r0 := s.start 233 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 233 r0 (by decide) (by decide)

private theorem fail_2019133 {O : ℕ→Prop} (s : Rules 2019133 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_2573561 {O : ℕ→Prop} (s : Rules 2573561 O) : False := by
  have r0 := s.start 89 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 89 r0 (by decide) (by decide)

private theorem fail_2522761 {O : ℕ→Prop} (s : Rules 2522761 O) : False := by
  have r0 := s.start 3217 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 3217 r0 (by decide) (by decide)

private theorem fail_6610411 {O : ℕ→Prop} (s : Rules 6610411 O) : False := by
  have r0 := s.start 31337 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 31337 r0 (by decide) (by decide)

private theorem fail_3977069 {O : ℕ→Prop} (s : Rules 3977069 O) : False := by
  have r0 := s.start 137 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 137 r0 (by decide) (by decide)

private theorem fail_4709197 {O : ℕ→Prop} (s : Rules 4709197 O) : False := by
  have r0 := s.start 137 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 137 r0 (by decide) (by decide)

private theorem fail_6684971 {O : ℕ→Prop} (s : Rules 6684971 O) : False := by
  have r0 := s.start 41 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 41 r0 (by decide) (by decide)

private theorem fail_3767017 {O : ℕ→Prop} (s : Rules 3767017 O) : False := by
  have r0 := s.start 193 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 193 r0 (by decide) (by decide)

private theorem fail_382001 {O : ℕ→Prop} (s : Rules 382001 O) : False := by
  have r0 := s.start 2281 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 2281 r0 (by decide) (by decide)

private theorem fail_7507993 {O : ℕ→Prop} (s : Rules 7507993 O) : False := by
  have r0 := s.start 1588786132520167226257513201 FermatK4PartnerLucas.prime_1588786132520167226257513201 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.spent 1588786132520167226257513201 223 7 r0 (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

private theorem fail_1198819 {O : ℕ→Prop} (s : Rules 1198819 O) : False := by
  have r0 := s.start 58943513 FermatK4PartnerLucas.prime_58943513 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.residue 58943513 r0 (by decide) (by decide)

private theorem fail_7336829 {O : ℕ→Prop} (s : Rules 7336829 O) : False := by
  have r0 := s.start 2025281 FermatK4PartnerLucas.prime_2025281 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.residue 2025281 r0 (by decide) (by decide)

private theorem fail_2460959 {O : ℕ→Prop} (s : Rules 2460959 O) : False := by
  have r0 := s.start 123576697 FermatK4PartnerLucas.prime_123576697 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.spent 123576697 223 7 r0 (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

private theorem fail_1174141 {O : ℕ→Prop} (s : Rules 1174141 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_4059037 {O : ℕ→Prop} (s : Rules 4059037 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_14333497 {O : ℕ→Prop} (s : Rules 14333497 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_5479673 {O : ℕ→Prop} (s : Rules 5479673 O) : False := by
  have r0 := s.start 1409 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 1409 r0 (by decide) (by decide)

private theorem fail_7696849 {O : ℕ→Prop} (s : Rules 7696849 O) : False := by
  have r0 := s.start 193 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 193 r0 (by decide) (by decide)

private theorem fail_10032541 {O : ℕ→Prop} (s : Rules 10032541 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_10956817 {O : ℕ→Prop} (s : Rules 10956817 O) : False := by
  have r0 := s.start 31393 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 31393 r0 (by decide) (by decide)

private theorem fail_15585001 {O : ℕ→Prop} (s : Rules 15585001 O) : False := by
  have r0 := s.start 233 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 233 r0 (by decide) (by decide)

private theorem fail_6805471 {O : ℕ→Prop} (s : Rules 6805471 O) : False := by
  have r0 := s.start 13921 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 13921 r0 (by decide) (by decide)

private theorem fail_11210929 {O : ℕ→Prop} (s : Rules 11210929 O) : False := by
  have r0 := s.start 7898350694277125530015263841 FermatK4PartnerLucas.prime_7898350694277125530015263841 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.spent 7898350694277125530015263841 607 19 r0 (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

private theorem fail_2968261 {O : ℕ→Prop} (s : Rules 2968261 O) : False := by
  have r0 := s.start 353 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 353 r0 (by decide) (by decide)

private theorem fail_3396661 {O : ℕ→Prop} (s : Rules 3396661 O) : False := by
  have r0 := s.start 197446204673 FermatK4PartnerLucas.prime_197446204673 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.residue 197446204673 r0 (by decide) (by decide)

private theorem fail_7008887 {O : ℕ→Prop} (s : Rules 7008887 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_13547047 {O : ℕ→Prop} (s : Rules 13547047 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_6279257 {O : ℕ→Prop} (s : Rules 6279257 O) : False := by
  have r0 := s.start 118633 FermatK4PartnerLucas.prime_118633 (by decide) (by decide) (by decide) (by decide +kernel)
  have r1 := s.follow 118633 23 r0 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 23 r1 (by decide) (by decide)

private theorem fail_2268977 {O : ℕ→Prop} (s : Rules 2268977 O) : False := by
  have r0 := s.start 97 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 97 r0 (by decide) (by decide)

private theorem fail_9326419 {O : ℕ→Prop} (s : Rules 9326419 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_12356959 {O : ℕ→Prop} (s : Rules 12356959 O) : False := by
  have r0 := s.start 240256217 FermatK4PartnerLucas.prime_240256217 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.residue 240256217 r0 (by decide) (by decide)

private theorem fail_16928173 {O : ℕ→Prop} (s : Rules 16928173 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_5666789 {O : ℕ→Prop} (s : Rules 5666789 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_15110413 {O : ℕ→Prop} (s : Rules 15110413 O) : False := by
  have r0 := s.start 41 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 41 r0 (by decide) (by decide)

private theorem fail_13939381 {O : ℕ→Prop} (s : Rules 13939381 O) : False := by
  have r0 := s.start 3819706793057 FermatK4PartnerLucas.prime_3819706793057 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.residue 3819706793057 r0 (by decide) (by decide)

private theorem fail_2354503 {O : ℕ→Prop} (s : Rules 2354503 O) : False := by
  have r0 := s.start 2417 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 2417 r0 (by decide) (by decide)

private theorem fail_9592129 {O : ℕ→Prop} (s : Rules 9592129 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_1564573 {O : ℕ→Prop} (s : Rules 1564573 O) : False := by
  have r0 := s.start 617 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 617 r0 (by decide) (by decide)

private theorem fail_5883919 {O : ℕ→Prop} (s : Rules 5883919 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_12916159 {O : ℕ→Prop} (s : Rules 12916159 O) : False := by
  have r0 := s.start 1697 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 1697 r0 (by decide) (by decide)

private theorem fail_7717891 {O : ℕ→Prop} (s : Rules 7717891 O) : False := by
  have r0 := s.start 18035737073 FermatK4PartnerLucas.prime_18035737073 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.residue 18035737073 r0 (by decide) (by decide)

private theorem fail_877577 {O : ℕ→Prop} (s : Rules 877577 O) : False := by
  have r0 := s.start 89 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 89 r0 (by decide) (by decide)

private theorem fail_11026987 {O : ℕ→Prop} (s : Rules 11026987 O) : False := by
  have r0 := s.start 1984361 FermatK4PartnerLucas.prime_1984361 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.residue 1984361 r0 (by decide) (by decide)

private theorem fail_13933207 {O : ℕ→Prop} (s : Rules 13933207 O) : False := by
  have r0 := s.start 256121 FermatK4PartnerLucas.prime_256121 (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.residue 256121 r0 (by decide) (by decide)

private theorem fail_589993 {O : ℕ→Prop} (s : Rules 589993 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_7848689 {O : ℕ→Prop} (s : Rules 7848689 O) : False := by
  have r0 := s.start 137 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 137 r0 (by decide) (by decide)

private theorem fail_3357217 {O : ℕ→Prop} (s : Rules 3357217 O) : False := by
  have r0 := s.start 41 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 41 r0 (by decide) (by decide)

private theorem fail_10391677 {O : ℕ→Prop} (s : Rules 10391677 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_1922233 {O : ℕ→Prop} (s : Rules 1922233 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_14953891 {O : ℕ→Prop} (s : Rules 14953891 O) : False := by
  have r0 := s.start 10313 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 10313 r0 (by decide) (by decide)

private theorem fail_4940629 {O : ℕ→Prop} (s : Rules 4940629 O) : False := by
  have r0 := s.start 233 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 233 r0 (by decide) (by decide)

private theorem fail_11782453 {O : ℕ→Prop} (s : Rules 11782453 O) : False := by
  have r0 := s.start 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 17 r0 (by decide) (by decide)

private theorem fail_4485967 {O : ℕ→Prop} (s : Rules 4485967 O) : False := by
  have r0 := s.start 6737 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 6737 r0 (by decide) (by decide)

private theorem fail_5790887 {O : ℕ→Prop} (s : Rules 5790887 O) : False := by
  have r0 := s.start 87640081 FermatK4PartnerLucas.prime_87640081 (by decide) (by decide) (by decide) (by decide +kernel)
  have r1 := s.follow 87640081 97 r0 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s.gap 97 r1 (by decide) (by decide)

private theorem group0 {y : ℕ} {O : ℕ→Prop} (s : Rules y O) (mem : y∈choices0) : False := by
  simp only [choices0,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fail_6031423 s
  · exact fail_5247391 s
  · exact fail_13141267 s
  · exact fail_590171 s
  · exact fail_10597693 s
  · exact fail_2616491 s
  · exact fail_10585279 s
  · exact fail_5084969 s
  · exact fail_10914031 s
  · exact fail_5923051 s

private theorem group1 {y : ℕ} {O : ℕ→Prop} (s : Rules y O) (mem : y∈choices1) : False := by
  simp only [choices1,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fail_4443941 s
  · exact fail_60607 s
  · exact fail_4811371 s
  · exact fail_4526611 s
  · exact fail_4325791 s
  · exact fail_9882391 s
  · exact fail_2659073 s
  · exact fail_7489607 s
  · exact fail_5130571 s
  · exact fail_12824599 s

private theorem group2 {y : ℕ} {O : ℕ→Prop} (s : Rules y O) (mem : y∈choices2) : False := by
  simp only [choices2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fail_11208031 s
  · exact fail_9268159 s
  · exact fail_11063287 s
  · exact fail_6376121 s
  · exact fail_13791859 s
  · exact fail_11272627 s
  · exact fail_6932377 s
  · exact fail_8155451 s
  · exact fail_5391977 s
  · exact fail_1353383 s

private theorem group3 {y : ℕ} {O : ℕ→Prop} (s : Rules y O) (mem : y∈choices3) : False := by
  simp only [choices3,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fail_2861977 s
  · exact fail_3698117 s
  · exact fail_5217203 s
  · exact fail_13226611 s
  · exact fail_6173459 s
  · exact fail_7333057 s
  · exact fail_12405343 s
  · exact fail_3370253 s
  · exact fail_13144861 s
  · exact fail_2514119 s

private theorem group4 {y : ℕ} {O : ℕ→Prop} (s : Rules y O) (mem : y∈choices4) : False := by
  simp only [choices4,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fail_16684963 s
  · exact fail_8197093 s
  · exact fail_8459917 s
  · exact fail_1114297 s
  · exact fail_4240069 s
  · exact fail_584923 s
  · exact fail_8336771 s
  · exact fail_9706399 s
  · exact fail_608177 s
  · exact fail_15820351 s

private theorem group5 {y : ℕ} {O : ℕ→Prop} (s : Rules y O) (mem : y∈choices5) : False := by
  simp only [choices5,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fail_6929147 s
  · exact fail_4385123 s
  · exact fail_927137 s
  · exact fail_8803189 s
  · exact fail_10132033 s
  · exact fail_7302931 s
  · exact fail_2019133 s
  · exact fail_2573561 s
  · exact fail_2522761 s
  · exact fail_6610411 s

private theorem group6 {y : ℕ} {O : ℕ→Prop} (s : Rules y O) (mem : y∈choices6) : False := by
  simp only [choices6,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fail_3977069 s
  · exact fail_4709197 s
  · exact fail_6684971 s
  · exact fail_3767017 s
  · exact fail_382001 s
  · exact fail_7507993 s
  · exact fail_1198819 s
  · exact fail_7336829 s
  · exact fail_2460959 s
  · exact fail_1174141 s

private theorem group7 {y : ℕ} {O : ℕ→Prop} (s : Rules y O) (mem : y∈choices7) : False := by
  simp only [choices7,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fail_4059037 s
  · exact fail_14333497 s
  · exact fail_5479673 s
  · exact fail_7696849 s
  · exact fail_10032541 s
  · exact fail_10956817 s
  · exact fail_15585001 s
  · exact fail_6805471 s
  · exact fail_11210929 s
  · exact fail_2968261 s

private theorem group8 {y : ℕ} {O : ℕ→Prop} (s : Rules y O) (mem : y∈choices8) : False := by
  simp only [choices8,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fail_3396661 s
  · exact fail_7008887 s
  · exact fail_13547047 s
  · exact fail_6279257 s
  · exact fail_2268977 s
  · exact fail_9326419 s
  · exact fail_12356959 s
  · exact fail_16928173 s
  · exact fail_5666789 s
  · exact fail_15110413 s

private theorem group9 {y : ℕ} {O : ℕ→Prop} (s : Rules y O) (mem : y∈choices9) : False := by
  simp only [choices9,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fail_13939381 s
  · exact fail_2354503 s
  · exact fail_9592129 s
  · exact fail_1564573 s
  · exact fail_5883919 s
  · exact fail_12916159 s
  · exact fail_7717891 s
  · exact fail_877577 s
  · exact fail_11026987 s
  · exact fail_13933207 s

private theorem group10 {y : ℕ} {O : ℕ→Prop} (s : Rules y O) (mem : y∈choices10) : False := by
  simp only [choices10,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fail_589993 s
  · exact fail_7848689 s
  · exact fail_3357217 s
  · exact fail_10391677 s
  · exact fail_1922233 s
  · exact fail_14953891 s
  · exact fail_4940629 s
  · exact fail_11782453 s
  · exact fail_4485967 s
  · exact fail_5790887 s

theorem excluded {y : ℕ} {O : ℕ→Prop} (s : Rules y O) (mem : y∈choices) : False := by
  simp only [choices,List.mem_append,or_assoc] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h
  · exact group0 s h
  · exact group1 s h
  · exact group2 s h
  · exact group3 s h
  · exact group4 s h
  · exact group5 s h
  · exact group6 s h
  · exact group7 s h
  · exact group8 s h
  · exact group9 s h
  · exact group10 s h

end FermatK4PartnerPaths

/- In the short ordinary-source branch at dyadic index four, the odd
part of the other repeated prime's exponent is divisible by 3733. -/
namespace FermatK4PartnerActual
open Finset FermatBand7933 FermatActualExterior FermatOddSources

theorem order {n y h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀r:ℕ,r∈({65537,y}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (yl : 25000 ≤ y) (yu : y<17000000) (ym : y%3=2 → y<8500000)
    (core_in : ∀r∈core,r∣n)
    (gap : ∀r:ℕ,r.Prime → r≠2 → r∣n → ¬r^2∣n → r<49468 → r∈core)
    (oh : Odd h) (ey : n.factorization y=4*h) (hit : 116917561∣shift n y) :
    3733∣orderOf (-(y:ZMod 116917561)^4) ∧ orderOf (-(y:ZMod 116917561)^4)∣h := by
  let x := -(y:ZMod 116917561)^4
  rw [shift,ey] at hit
  have zero := (ZMod.natCast_eq_zero_iff (1+y^(4*h)) 116917561).mpr hit
  push_cast at zero
  have rt : x^h=1 := by
    dsimp only [x]
    rw [oh.neg_pow,←pow_mul]
    linear_combination -zero
  have dh : orderOf x∣h := orderOf_dvd_of_pow_eq_one rt
  refine ⟨?_,dh⟩
  change 3733∣orderOf x
  by_contra no
  let S : Finset ℕ := {65537,y}
  have ys := (spec y).mp (by simp)
  have ymemb : y∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨ys.1,(dvd_pow_self y (by decide : 2≠0)).trans ys.2.2,hn.2.ne'⟩
  have pairMin (r : ℕ) (mr : r∈S) : 25000 ≤ r := by
    simp only [S,mem_insert,mem_singleton] at mr
    rcases mr with eq|eq <;> omega
  obtain ⟨base,gap',res⟩ := FermatTwoEven7933.ordinary_data hn spec pairMin core_in gap
  have pf {r : ℕ} (mr : r∈ordinary n S) : r∈n.primeFactors :=
    mem_of_mem_erase (mem_filter.mp mr).1
  have single {r : ℕ} (mr : r∈ordinary n S) : n.factorization r=1 := by
    obtain ⟨rp,r2⟩ := prime mr
    have pos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (pf mr))
    by_contra! ne
    exact (mem_filter.mp mr).2 ((spec r).mpr ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have simple {r : ℕ} (mr : r∈ordinary n S) : shift n r=r+1 := by
    simp only [shift,single mr,pow_one,add_comm]
  have edge {r q : ℕ} (src : r∈n.primeFactors) (pr : q.Prime) (nt : q≠2)
      (nz : q≠65537) (ny : q≠y) (dv : q∣shift n r) : q∈ordinary n S := by
    exact mem_filter.mpr ⟨member hn src pr nt dv,by simpa only [S,mem_insert,mem_singleton,not_or] using And.intro nz ny⟩
  have rules : FermatK4PartnerPaths.Rules y (fun q=>q∈ordinary n S) := by
    constructor
    · intro q pr nt nz ny dv
      have layer := oh.nat_add_dvd_pow_add_pow (y^4) 1
      rw [one_pow,←pow_mul] at layer
      apply edge ymemb pr nt nz ny
      rw [shift,ey,add_comm]
      exact dv.trans layer
    · intro a q am pr nt nz ny dv
      exact edge (pf am) pr nt nz ny (by rwa [simple am])
    · intro q qm small missing
      exact missing (gap' q qm small)
    · intro q qm large wrong
      exact wrong (res q qm large)
    · intro a w q am wm qm dw da ne
      have mw := base wm
      have mq := base qm
      exact ne (unique hn (prime mq).1 (prime mq).2 (single mq) (pf am) (pf mw)
        (by rwa [simple am]) (by rwa [simple mw]))
  have od : Odd (orderOf x) := by
    apply Nat.not_even_iff_odd.mp
    intro ev
    exact oh.not_two_dvd_nat (ev.two_dvd.trans dh)
  have unit := pow_orderOf_eq_one x
  have force : 116917561∣1+y^(4*orderOf x) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    change (-(y:ZMod 116917561)^4)^(orderOf x)=1 at unit
    rw [od.neg_pow,←pow_mul] at unit
    linear_combination -unit
  exact FermatK4PartnerPaths.excluded rules (FermatK4PartnerWindow.candidates
    FermatK4PartnerLucas.prime_116917561 ys.1 yl yu ym od force no)

theorem forced {n y h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀r:ℕ,r∈({65537,y}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (yl : 25000 ≤ y) (yu : y<17000000) (ym : y%3=2 → y<8500000)
    (core_in : ∀r∈core,r∣n)
    (gap : ∀r:ℕ,r.Prime → r≠2 → r∣n → ¬r^2∣n → r<49468 → r∈core)
    (oh : Odd h) (ey : n.factorization y=4*h) (hit : 116917561∣shift n y) : 3733∣h := by
  obtain ⟨s,t⟩ := order hn spec yl yu ym core_in gap oh ey hit
  exact s.trans t

end FermatK4PartnerActual
