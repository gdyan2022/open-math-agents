import BinaryChildSieveSets10
import BinaryChildSieveSets11
import BinaryChildSieveSets12
import BinaryChildSieveSets25
import BinaryRank56Clash10
import BinaryRank56Clash11
import BinaryRank56Clash12
import FermatOrdinaryCountContext
import FermatRank60Clash00
import FermatRank60Clash02
import FermatRank60Sets00
import FermatRank60Sets01
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets05
import FermatRank60Sets12
import FermatRank62Extra083
import FermatRank62Sets07
import FermatRank62Sets09
import FermatRank62Sets11
import FermatRank62Sets18
import FermatRank62Tree090

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2962 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s412 FermatRank60Midwindow.lab962) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2963 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2964 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2960 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s412 FermatRank60Midwindow.lab1004) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n2961 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2962 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2958 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s412 FermatRank60Midwindow.lab1011) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n2959 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2960 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2956 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s412 FermatRank60Midwindow.lab1019) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n2957 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2958 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2954 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s412 FermatRank60Midwindow.lab1025) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n2955 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2956 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2952 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s412 FermatWindowSuccessorSieve.s1008) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n2953 c (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2954 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2950 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s412 FermatWindowSuccessorSieve.s1010) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70368206127103∈X
  · exact n2951 c (admitChoice h (req 70368206127103 hp) (FermatRank56Midwindow.kill70368206127103 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2952 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2969 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s514 FermatWindowSuccessorSieve.s1022) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2971 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab64 FermatRank60Midwindow.lab983) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2973 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab109 FermatRank60Midwindow.lab996) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2975 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab142 FermatRank60Midwindow.lab1028) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2977 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab166 FermatRank60Midwindow.lab1034) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2981 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab969 FermatRank60Midwindow.lab969) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2982 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab789 lab789) : False:=by
  exact c.completeState row2982 (by simpa only [same2982] using h) (close2982)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2980 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab789 FermatRank60Midwindow.lab969) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959903∈X
  · exact n2981 c (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2982 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2984 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1491 lab1491) : False:=by
  exact c.completeState row2984 (by simpa only [same2984] using h) (close2984)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2985 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab300 FermatRank60Midwindow.lab300) : False:=by
  exact c.completeState row2985 (by simpa only [same2985] using h) (close2985)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2983 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab300 lab1491) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959903∈X
  · exact n2984 c (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2985 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2979 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab300 FermatRank60Midwindow.lab969) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2980 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2983 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2989 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab976 FermatRank60Midwindow.lab976) : False:=by
  exact c.finish FermatRank60Midwindow.lab976 FermatRank60Midwindow.lab976 h 3000000000000001 32 112826992908061803179980270368835378758822381771991501779904680018729115187271854969263725661515269583137549357699972162524484206592 56413496454030935563091986065124839758670319393069975561312341351045035471383145704798843482099285298982740575379745298818642502283 [53137093411509956,115291987421996855]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2990 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab890 lab890) : False:=by
  exact c.finish lab890 lab890 h 3000000000000001 33 3525843528376931349374383449026105586213199430374734430622021250585284849602245467789491426922352174473048417428124130078890131456 1762921764188467957484594092629819504314182012503593964675053549858268943880201616077037818698516142694209726051623234204957222867 [25484704931707336,33279219938805610,49345168400158163,101731354657895875]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2988 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab890 FermatRank60Midwindow.lab976) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959903∈X
  · exact n2989 c (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2990 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2992 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab1496 lab1496) : False:=by
  exact c.finish lab1496 lab1496 h 3000000000000001 33 92498773656278853318344766839238770350139383163745654336412236707534747989532839437644462075332356816679006105501696 46249386828139492427847336147780510661877986212845628492068160806170449533690336734235279831635145147845624153474933 [23206028803615017,29392558932883768,41039078171518411,71082592561167934]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2993 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab423 FermatRank60Midwindow.lab423) : False:=by
  exact c.finish FermatRank60Midwindow.lab423 FermatRank60Midwindow.lab423 h 3000000000000001 34 2890586676758714166198273963726211573441855723867051698012882397110460874672901232426389439854136150521218940796928 1445293338379360139493823309001588556540472865622540613636700455510168211746756597571277037640531952951540419932717 [16077757798993435,18524865987281031,22098591777404270,27809605861748892,38393149184671340]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2991 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab423 lab1496) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1443671237959903∈X
  · exact n2992 c (admitChoice h (req 1443671237959903 hp) (FermatRank60Midwindow.kill1443671237959903 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2993 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2987 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab423 FermatRank60Midwindow.lab976) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n2988 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2991 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2995 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab591 FermatRank60Midwindow.lab1006) : False:=by
  exact c.finish lab591 FermatRank60Midwindow.lab1006 h 1219767446077951 34 2756678272970880666921876872755252431337218974940349290860063931570492624924565536905660095075737143059939328 1378339136485446481769691310348975256738516601176599187463600738086217486097900053312311644474578543832015789 [7622182379601422,9063851594040548,11343463424996277,15490864258675850,25394652036835521]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2996 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s448 lab1504) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s448 lab1504 h 1219767446077951 35 5384137251896251302581790767100102404955505810430369708711062366348618408055792064268867373194799107538944 2692068625948140908436905883070196660293969866277647375590485968061839188722634776848567158235974829879853 [6175624316850860,7013758618370664,8193085943737877,9975193010595649,12980870197868909,19128978935659689]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2994 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s448 FermatRank60Midwindow.lab1006) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n2995 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2996 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2986 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s448 FermatRank60Midwindow.lab1013) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n2987 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2994 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2978 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s448 FermatRank60Midwindow.lab1021) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n2979 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2986 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n2976 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatWindowSuccessorSieve.s448 FermatRank60Midwindow.lab1034) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:152470918411831∈X
  · exact n2977 c (admitChoice h (req 152470918411831 hp) (FermatRank60Midwindow.kill152470918411831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n2978 c (exclude h req hp (by decide +kernel))

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n2976
