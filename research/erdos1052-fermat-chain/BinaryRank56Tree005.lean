import BinaryRank56Clash08
import BinaryRank56Clash09
import BinaryRank56Context
import BinaryRank56Sets08
import BinaryRank56Sets09
import BinaryRank56Sets10
import BinaryRank56Sets11
import BinaryRank56Sets19
import BinaryRank56Sets20

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n96 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set334 set782) : False := by
  exact c.close set334 set782 h 4764716586241 31 1586266434501218515077209504327761249447953455485168422403863982626271851334119398047744 793133217250611731465289971866882656452193117566613837593075597424986696550935011258903 [9938503789001913] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n99 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set344 set441) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n101 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set355 set803) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n103 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set358 set439) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n105 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set362 set440) : False := by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n106 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set340 set800) : False := by
  exact c.close set340 set800 h 61299643920583 31 59047734302085273227718484972781308637031760902129682777019964583821471978063771184416240242262016 29523867151043245096237478441186472938470518135546667310199105396465798138238794714952770280421599 [1504135393921683,6982365294134223] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n104 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set340 set801) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 30649354287367∈X
  · exact n105 c (admitChoice h (req 30649354287367 hp) (kill30649354287367 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n106 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n102 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set340 set802) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 22557363029791∈X
  · exact n103 c (admitChoice h (req 22557363029791 hp) (kill22557363029791 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n104 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n100 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set340 set803) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 7674622441183∈X
  · exact n101 c (admitChoice h (req 7674622441183 hp) (kill7674622441183 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n102 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n98 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set340 set804) : False := by
  have req:=forces c.law c.sub
  by_cases hp : 5639340757447∈X
  · exact n99 c (admitChoice h (req 5639340757447 hp) (kill5639340757447 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n100 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n108 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set342 set434) : False := by
  exact c.close set342 set434 h 7674622441183 31 99141652156326157192325594020485078090497090967823026400241498914141990708382462377984 49570826078165713792524623599928917745223746269625158736772395655946391903856124034593 [583142732998452] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n110 {X : Finset ℕ} (c : Context 54 X) (h : Bounds X set353 set796) : False := by
  exact c.close set353 set796 h 22557363029791 31 612096198180462816154501755156337970787293057763336780781929403669960428385962153893328584704 306048099090262069918923829199597738762475581871430381458221167463961383068919760974066101639 [309423392534425] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FermatRank56Midwindow
