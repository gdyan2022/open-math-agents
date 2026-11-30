import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Case550
import FermatRank60Clash03
import FermatRank60Context
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets07
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets10
import FermatRank60Sets14
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank60Tree014

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank60Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n528 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab1197 lab1197) : False:=by
  exact c.finish lab1197 lab1197 h 3000000000000001 33 468197503126209791629377454869483303327843139693682744678053448734225835518571888992240944123291024800874496 234098751563105085565260721439761673930063152037928100210873330543819269356173137240736582422002018177737177 [40712703631937086,67054397651003063,215440636071592194]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n529 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab20 FermatRank58Midwindow.lab20) : False:=by
  exact c.finish FermatRank58Midwindow.lab20 FermatRank58Midwindow.lab20 h 3000000000000001 34 14631171972694055988418045464671353228995098115427585771189170272944557359955371531007529503852844525027328 7315585986347037775166620835020309649823833504491280706848076792679599330686248008527988116691548940304597 [25430017566383075,32879356362064675,47737257792621946,91987416621245124,8175985967784377430]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n527 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab20 lab1197) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1899534375366751∈X
  · exact n528 c (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n529 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n523 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab20 lab1203) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n524 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n527 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n521 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab20 FermatRank58Midwindow.lab54) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n522 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n523 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n532 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab461 FermatRank58Midwindow.lab58) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n535 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab1189 lab1243) : False:=by
  exact c.finish lab1189 lab1243 h 2325376196328721 32 571092072648330864959652222373223143601832489653796652235621304727182202613434890933804966120618568512384124517734984712192 285546036324165690361656903274328154768303330471825731142653954064769973499831552728497183781773614233825965857531559710967 [35432791578636707,65527989617233672]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n536 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab623 lab1236) : False:=by
  exact c.finish lab623 lab1236 h 2325376196328721 33 71386509081041358119956527796652892950229061206724581529452663090897775326679361366725620765077321064048015564716873089024 35693254540520733535237201374876812825758711886755013578139395692544580638284533548430758707751776184509708205775276271871 [21622245085408066,29192604264061382,46537455513934496,127069023827132054]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n534 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab623 lab1243) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1604910353022967∈X
  · exact n535 c (admitChoice h (req 1604910353022967 hp) (kill1604910353022967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n536 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n538 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab1188 lab1239) : False:=by
  exact c.finish lab1188 lab1239 h 2325376196328721 33 468197503126209791629377454869483303327843139693682744678053448734225835518571888992240944123291024800874496 234098751563105299154344935764048758422562431383357780687885182092627052837848224826893828094746851802775817 [19153233962177760,24750394397208192,35926585948944286]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n539 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab25 lab1233) : False:=by
  exact c.finish FermatRank58Midwindow.lab25 lab1233 h 2325376196328721 34 58524687890776223953672181858685412915980392461710343084756681091778229439821486124030118015411378100109312 29262343945388180627301515396237286036822644636229004267179555947022435186926760876330709001952591122929921 [14492541135614947,17223413939171009,21534921628110491,29358269071367073,47932310517940741]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n537 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab25 lab1239) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1604910353022967∈X
  · exact n538 c (admitChoice h (req 1604910353022967 hp) (kill1604910353022967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n539 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n533 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab25 lab1243) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n534 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n537 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n531 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab25 FermatRank58Midwindow.lab58) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n532 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n533 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n542 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab475 lab724) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n544 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab630 lab1255) : False:=by
  exact c.finish lab630 lab1255 h 1899534375366751 33 1115414204391271220624320746822701452347329081355071586397697860795277739479365021355087824454333141625750243198701142016 557707102195636549376131784921912872308890910196381261319353829869928398919064856252193305326926239426961142885436504189 [19598594912327838,27649386352458899,49135798661370031,287191905789252504]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n545 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab28 lab1248) : False:=by
  exact c.finish FermatRank58Midwindow.lab28 lab1248 h 1899534375366751 34 914448248293378499276127841541959576812193632214224110699323142059034834997210720687970593990802782814208 457224124146690394354706464261195858077742494419188783742047535336872772625233914263099374826407180619139 [13580321664972091,16690456639491312,22057815266100895,33539323429931041,75406559989608130]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n543 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab28 lab1255) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n544 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n545 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n541 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank58Midwindow.lab28 FermatRank58Midwindow.lab66) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n542 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n543 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n549 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab728 lab728) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n550 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab477 lab477) : False:=by
  exact c.completeState row550 (by simpa only [row550_eq] using h) (close550)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n548 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab477 lab728) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n549 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n550 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n551 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab433 lab1257) : False:=by
  exact c.finish lab433 lab1257 h 1219767446077951 34 3835473945609910613027860110290807220861691000370649044402613852030778044568140914624437814258000075168763871232 1917736972804962551754968565171358412629530106217704294346149522964334942525490506938472735684352094631334861699 [8999432417610449,11155478997348382,14964744743160011,23511016571449241,60156115156304248]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n547 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab433 lab1272) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n548 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n551 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n554 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab535 lab876) : False:=by
  exact c.finish lab535 lab876 h 1219767446077951 33 958883117574450347312953445618166476568651745190777688686424652177967455699395184027640461094003871636715995136 479441558787226626029364964134084275230528298722761789786547964505577960657774311209834901533052818997228562387 [10893601476640605,14483093029629145,22307865438837100]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n555 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab469 lab718) : False:=by
  exact c.finish lab469 lab718 h 1219767446077951 34 1872818589012598334595612198472981399548147939825737673215673148785092686912881218803985275574226311790460928 936409294506303134002186115547700246161557007678496085520760262143111066801890011574489034876489566316534099 [8026289071000392,9659711008574558,12324648821504376,17449114418390402,31355627493613353]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n553 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X lab469 lab876) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n554 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n555 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n556 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set378 lab1288) : False:=by
  exact c.finish FermatRank56Midwindow.set378 lab1288 h 828652498124287 35 7144126939792019525594748762046559193845262751673625864838462047336209648415708755374770265553146740736 3572063469896035948653406103770363270122237590662018764249367850411970684142165900888983511087215369091 [4774417964220975,5551964908509298,6711164347037211,8624404608004752,12382057988650981,23133081207859690]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n552 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set378 lab1290) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n553 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n556 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n546 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set378 FermatRank58Midwindow.lab80) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n547 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n552 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n540 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set378 FermatRank58Midwindow.lab82) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n541 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n546 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n530 {X:Finset ℕ} (c:Context 595589187384 X) (h:Bounds X FermatRank56Midwindow.set378 FermatRank58Midwindow.lab83) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n531 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n540 c (exclude h req hp (by decide +kernel))

end FermatRank60Midwindow
#print axioms FermatRank60Midwindow.n530
