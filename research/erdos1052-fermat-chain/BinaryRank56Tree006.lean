import BinaryRank56Clash06
import BinaryRank56Clash07
import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Context
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets19
import BinaryRank56Sets20
import BinaryRank56Tree002
import BinaryRank56Tree004
import BinaryRank56Tree005

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n111 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set316 set794) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n109 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set316 set796) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7674622441183∈X
  · exact n110 c (admitChoice h (req 7674622441183 hp) (kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n111 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n107 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set316 set798) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5639340757447∈X
  · exact n108 c (admitChoice h (req 5639340757447 hp) (kill5639340757447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n109 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n97 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set316 set804) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4764716586241∈X
  · exact n98 c (admitChoice h (req 4764716586241 hp) (kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n107 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n95 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set316 set806) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4398180729727∈X
  · exact n96 c (admitChoice h (req 4398180729727 hp) (kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n97 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n69 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set316 set807) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 4398113619967∈X
  · exact n70 c (admitChoice h (req 4398113619967 hp) (kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n95 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n67 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set316 set808) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 2199006445567∈X
  · exact n68 c (admitChoice h (req 2199006445567 hp) (kill2199006445567 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n69 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n65 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set316 set809) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 1409835189361∈X
  · exact n66 c (admitChoice h (req 1409835189361 hp) (kill1409835189361 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n67 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n112 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set266 set810) : False := by
  exact c.close set266 set810 h 1409835189361 33 378195389390282276887228370744648277627933849211971383667913432747428858598260736 189097694695652073404040941568878215604374889551714882968204345639744160049637607 [12213343005036,16058935011476,24155391295526,52259834883904] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n64 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set266 set811) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 404616347647∈X
  · exact n65 c (admitChoice h (req 404616347647 hp) (kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n112 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n62 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set266 set812) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 88114671487∈X
  · exact n63 c (admitChoice h (req 88114671487 hp) (kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n64 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n113 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set239 set784) : False := by
  exact lower_fail h c.low nonnegative (by decide +kernel)
end FermatRank56Midwindow
