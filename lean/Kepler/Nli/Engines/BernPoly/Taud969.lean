/-
Kepler.Text.TaylorSecond.NLI6.BernP1.Taud969 — lane `bernpoly-p1-poly-w1`.

Kernel-reflected flat-box Bernstein closure of `mainEstimate_9692636487`
(`(taudD2numX < 0 ∨ deltaY < 0) ∨ deltaY > 15`, 4-var, **8 leaves!**)
and shared staged `S = 200` `taud` polynomials reused by `Taud687`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Engines.BernPoly.Box
public import Kepler.Text.Local.Scs.MainEstimate

public import Kepler.Text.Local.Scs.AppendixConcl


@[expose] public section

set_option autoImplicit false

namespace Kepler.Nli.Engines.BernPoly.Taud969

open Kepler.Text
open Kepler.Nli.Engines.BernPoly
open Kepler.Nli.Engines.BernPoly.Subbox
open Kepler.Nli.Engines.BernPoly.Box

def pY1 : Poly 4 := pLin 400 104 0
def pY2 : Poly 4 := pLin 400 104 1
def pY3 : Poly 4 := pLin 400 104 2
def pX4 : Poly 4 := pLin 362404 250685 3
def pC4 : Poly 4 := pConst 160000

def pD : Poly 4 := pDeltaX (pSq pY1) (pSq pY2) (pSq pY3) pX4 pC4 pC4
def pD1 : Poly 4 := pDeltaX1 (pSq pY1) (pSq pY2) (pSq pY3) pX4 pC4 pC4
def pMU : Poly 4 := pSub (pSub (pSub (pConst 4776) (pMul (pConst 7) pY1)) pY2) pY3

def pD_lit : Poly 4 :=
  [
  [
    [
      [6818761725440000, -9819150956800000, -10054875076000000],
      [4824322048000000, 3337118720000000],
      [-480396533760000, 433825433600000],
      [-287965184000000],
      [-18717736960000]],
    [[4824322048000000, 3337118720000000], [-293530664960000, -1735301734400000], [-38158986444800, -225589225472000]],
    [[-480396533760000, 433825433600000], [-38158986444800, -225589225472000], [-4960668237824, -29326599311360]],
    [[-287965184000000]],
    [[-18717736960000]]],
  [
    [
      [-1278565950771200, -8443077217536000, -5228535039520000],
      [2508647464960000, 1735301734400000],
      [326124170444800, 225589225472000]],
    [[2508647464960000, 1735301734400000]],
    [[326124170444800, 225589225472000]]],
  [
    [
      [-2674861038560256, -2832901772679680, -679709555137600],
      [326124170444800, 225589225472000],
      [42396142157824, 29326599311360]],
    [[326124170444800, 225589225472000]],
    [[42396142157824, 29326599311360]]],
  [[[-652248340889600, -451178450944000]]],
  [[[-42396142157824, -29326599311360]]]]

def pD1_lit : Poly 4 :=
  [
  [
    [[-15367379216, -101479293480, -62842969225], [30152012800, 20856992000], [3919761664, 2711408960]],
    [[30152012800, 20856992000]],
    [[3919761664, 2711408960]]],
  [[[-60304025600, -41713984000]]],
  [[[-7839523328, -5422817920]]]]

theorem pD_lit_eq : pTrim pD = pD_lit := by decide +kernel
theorem pD1_lit_eq : pTrim pD1 = pD1_lit := by decide +kernel

def pDP : Poly 4 := pMul (pConst 2) (pMul pD1_lit pY1)
def pDPP : Poly 4 := pAdd (pMul (pConst (-8)) (pMul (pSq pY1) pX4)) (pMul (pConst 2) pD1_lit)

def pDP_lit : Poly 4 :=
  [
  [
    [
      [-12293903372800, -81183434784000, -50274375380000],
      [24121610240000, 16685593600000],
      [3135809331200, 2169127168000]],
    [[24121610240000, 16685593600000]],
    [[3135809331200, 2169127168000]]],
  [
    [[-51439635356928, -54478880243840, -13071337598800], [6271618662400, 4338254336000], [815310426112, 563973063680]],
    [[6271618662400, 4338254336000]],
    [[815310426112, 563973063680]]],
  [[[-18814855987200, -13014763008000]]],
  [[[-1630620852224, -1127946127360]]]]

def pDPP_lit : Poly 4 :=
  [
  [
    [[-494611878432, -523835386960, -125685938450], [60304025600, 41713984000], [7839523328, 5422817920]],
    [[60304025600, 41713984000]],
    [[7839523328, 5422817920]]],
  [[[-361824153600, -250283904000]]],
  [[[-47037139968, -32536907520]]]]

theorem pDP_lit_eq : pTrim pDP = pDP_lit := by decide +kernel
theorem pDPP_lit_eq : pTrim pDPP = pDPP_lit := by decide +kernel

/-- `-400 * 200^11 * taudD2numX`. -/
def pNegTD2 : Poly 4 :=
  pSub (pAdd (pMul (pConst 28) (pMul pD_lit pDP_lit)) (pMul pMU (pSq pDP_lit)))
    (pMul (pConst 2) (pMul pMU (pMul pD_lit pDPP_lit)))

def pNegTD2_lit : Poly 4 :=
  [
  [
    [
      [5762973736284004077666304000000, -12794249898815892973813760000000, 3608033452072925408870400000000, 30987019822225720085504000000000, 14154071791155240808640000000000],
      [6175168157436708703436800000000, -10040253782428272492544000000000, -22754474734583490396160000000000, -8891892638495971020800000000000],
      [2898073180146901469626368000000, 3864900271681892709826560000000, -478922004006195567001600000000, -1221376951099069227008000000000],
      [88905350247568610689024000000, 1120931188056978588958720000000, 732839395088546293350400000000],
      [-175006279652977992469053440000, -41990656511901112152883200000, 54692229687189059403776000000],
      [-33454026106999111145226240000, -22433682316218615411507200000, 489331717779392823296000000],
      [-2002682073922087933706240000, -1385311298167676443033600000],
      [-30521532193419862999040000, -21112598916975139225600000]],
    [
      [6175168157436708703436800000000, -10040253782428272492544000000000, -22754474734583490396160000000000, -8891892638495971020800000000000],
      [5578090470995637079438786560000, 6933873338089527912903475200000, 4917096594505711314403328000000, 1929775582736529378672640000000],
      [167100126398988432444280012800, -147649353301575777752449024000, 246166854979445185559920640000, 296236255367999961944883200000],
      [-192285714463756843264193331200, -359977252471773583773794304000, -148474253137917818926530560000, 5897505849592648553267200000],
      [-20695733528384384407909171200, -34915446423502589354049536000, -14249339621735919014379520000],
      [-1001346906486465778365235200, -1060510204290719291539456000, -254452493245284268113920000],
      [-30521532193419862999040000, -21112598916975139225600000]],
    [
      [2898073180146901469626368000000, 3864900271681892709826560000000, -478922004006195567001600000000, -1221376951099069227008000000000],
      [167100126398988432444280012800, -147649353301575777752449024000, 246166854979445185559920640000, 296236255367999961944883200000],
      [-115597729526941436234522689536, -254793058633357559809305477120, -56736451520136374759836876800, 44408219047432643606102016000],
      [-33896404449350123302793773056, -62856578548107245499732459520, -26152296956840815986592972800, 766675760447044311924736000],
      [-2533442890563289288336736256, -4890218148096806227730759680, -2170479767382274807011737600],
      [-38610501262980962190360576, -74528529806868090223329280, -33078824121886954854809600]],
    [
      [88905350247568610689024000000, 1120931188056978588958720000000, 732839395088546293350400000000],
      [-192285714463756843264193331200, -359977252471773583773794304000, -148474253137917818926530560000, 5897505849592648553267200000],
      [-33896404449350123302793773056, -62856578548107245499732459520, -26152296956840815986592972800, 766675760447044311924736000],
      [-1188015423476337298164940800, -2293185532519018160717824000, -1017809972981137072455680000],
      [-38610501262980962190360576, -74528529806868090223329280, -33078824121886954854809600]],
    [
      [-175006279652977992469053440000, -41990656511901112152883200000, 54692229687189059403776000000],
      [-20695733528384384407909171200, -34915446423502589354049536000, -14249339621735919014379520000],
      [-2533442890563289288336736256, -4890218148096806227730759680, -2170479767382274807011737600],
      [-38610501262980962190360576, -74528529806868090223329280, -33078824121886954854809600]],
    [
      [-33454026106999111145226240000, -22433682316218615411507200000, 489331717779392823296000000],
      [-1001346906486465778365235200, -1060510204290719291539456000, -254452493245284268113920000],
      [-38610501262980962190360576, -74528529806868090223329280, -33078824121886954854809600]],
    [
      [-2002682073922087933706240000, -1385311298167676443033600000],
      [-30521532193419862999040000, -21112598916975139225600000]],
    [[-30521532193419862999040000, -21112598916975139225600000]]],
  [
    [
      [-8598766805173841159328890880000, 5629148899186003659993907200000, 43203954836599651780288512000000, 40306144026817995492741120000000, 11040175997101087830739200000000],
      [-6329613854757026229387264000000, -22978247380458361328762880000000, -22703468807549026546483200000000, -6804814441837671407616000000000],
      [2872614361366317350560727040000, 1858937569861913300749516800000, -1465869166274394332725248000000, -952674021857273997066240000000],
      [782289653600645220925440000000, 1194120714757262750515200000000, 451690816411747221504000000000],
      [-24644523126695541205893120000, 27519195196172603385446400000, 30827898220101747867648000000],
      [-13382517961730247622656000000, -9257062602058330275840000000],
      [-640952176061817122979840000, -443364577256477923737600000]],
    [
      [-6329613854757026229387264000000, -22978247380458361328762880000000, -22703468807549026546483200000000, -6804814441837671407616000000000],
      [4741273363599615912270888960000, 8798728744011635056390963200000, 5194924310227530528718848000000, 952674021857273997066240000000],
      [399952488219195769518607564800, 700290697569370313736585216000, 472079292944292719056650240000, 123847622841445619618611200000],
      [-71411174692709790583357440000, -151263401156532568798003200000, -70463767360232566554624000000],
      [-4828394872016007907717939200, -11064796403402915841048576000, -5343502358150969630392320000]],
    [
      [2872614361366317350560727040000, 1858937569861913300749516800000, -1465869166274394332725248000000, -952674021857273997066240000000],
      [399952488219195769518607564800, 700290697569370313736585216000, 472079292944292719056650240000, 123847622841445619618611200000],
      [2188033227007192578259943424, 18385871096979195230504878080, 34946395322670841019380531200, 16100190969387930550419456000],
      [-12100824912521798591132467200, -21613097434993092949180416000, -9160289756830233652101120000],
      [-810820526522600205997572096, -1565099125944229894689914880, -694655306559626051951001600]],
    [
      [782289653600645220925440000000, 1194120714757262750515200000000, 451690816411747221504000000000],
      [-71411174692709790583357440000, -151263401156532568798003200000, -70463767360232566554624000000],
      [-12100824912521798591132467200, -21613097434993092949180416000, -9160289756830233652101120000]],
    [
      [-24644523126695541205893120000, 27519195196172603385446400000, 30827898220101747867648000000],
      [-4828394872016007907717939200, -11064796403402915841048576000, -5343502358150969630392320000],
      [-810820526522600205997572096, -1565099125944229894689914880, -694655306559626051951001600]],
    [[-13382517961730247622656000000, -9257062602058330275840000000]],
    [[-640952176061817122979840000, -443364577256477923737600000]]],
  [
    [
      [-4211836158591635989906115788800, 22009162257873475390200348672000, 42493639597923300344060805120000, 21618555240996190178425651200000, 2870445759246282835992192000000],
      [-9257125502746684824748032000000, -16362202347764182528819200000000, -9348126902948383196774400000000, -1701203610459417851904000000000],
      [362618255906216711542957670400, -738456622975656815002386432000, -1042401338458140458790420480000, -247695245682891239237222400000],
      [435786865584506551664640000000, 407556703775287211458560000000, 73399757666908923494400000000],
      [31635691378513546040259379200, 29608154436789234277810176000, 5343502358150969630392320000],
      [183129193160519177994240000, 126675593501850835353600000]],
    [
      [-9257125502746684824748032000000, -16362202347764182528819200000000, -9348126902948383196774400000000, -1701203610459417851904000000000],
      [1315196084984447277402685440000, 3264436473458797736833843200000, 1628797083980760480743424000000],
      [203091299221450896742495027200, 476303147354288858087817216000, 232295553064233361075077120000],
      [3190709236449268854895411200, 4414205941100456743796736000, 1526714959471705608683520000],
      [183129193160519177994240000, 126675593501850835353600000]],
    [
      [362618255906216711542957670400, -738456622975656815002386432000, -1042401338458140458790420480000, -247695245682891239237222400000],
      [203091299221450896742495027200, 476303147354288858087817216000, 232295553064233361075077120000],
      [27759551758870548349647323136, 66720986626017562344900526080, 32870173077425821754956185600],
      [48533814417366595147923456, 320495585339357705986375680, 198472944731321729128857600]],
    [
      [435786865584506551664640000000, 407556703775287211458560000000, 73399757666908923494400000000],
      [3190709236449268854895411200, 4414205941100456743796736000, 1526714959471705608683520000],
      [48533814417366595147923456, 320495585339357705986375680, 198472944731321729128857600]],
    [
      [31635691378513546040259379200, 29608154436789234277810176000, 5343502358150969630392320000],
      [183129193160519177994240000, 126675593501850835353600000]],
    [[183129193160519177994240000, 126675593501850835353600000]]],
  [
    [
      [3456110060892869890148169416704, 15735270036104213157744596746240, 17327849362379321056420669030400, 5960579674654041929544392704000, 248771965801344512452656640000],
      [-3560052317172575609913186713600, -5196332547799386062755725312000, -2078574425171483438080327680000, -129745128691038268171878400000],
      [-313468524396480899228035448832, -565982663129276872384776765440, -272549007765373551444335001600, -21466921292517240733892608000],
      [44568609562458453646403174400, 38922066771546696457388032000, 5597954851396253898506240000],
      [3104355721929001962584408064, 2816857726322064958077009920, 463103537706417367967334400]],
    [
      [-3560052317172575609913186713600, -5196332547799386062755725312000, -2078574425171483438080327680000, -129745128691038268171878400000],
      [98955051489449121090109440000, 311797232063550191776563200000, 168330110916111131213824000000],
      [16054865930077654596609638400, 44947846109361981674749952000, 23409629378566152666480640000]],
    [
      [-313468524396480899228035448832, -565982663129276872384776765440, -272549007765373551444335001600, -21466921292517240733892608000],
      [16054865930077654596609638400, 44947846109361981674749952000, 23409629378566152666480640000],
      [2501924771648500048695656448, 6417066766560116994411069440, 3241724763944921575771340800]],
    [[44568609562458453646403174400, 38922066771546696457388032000, 5597954851396253898506240000]],
    [[3104355721929001962584408064, 2816857726322064958077009920, 463103537706417367967334400]]],
  [
    [
      [2662935679542602546278293307392, 5441519563742451063594040688640, 3705557572471818790877174169600, 840925359093415757210370048000],
      [-557929181179568150360849645568, -767063622747888944820843970560, -260312130466055996809504358400, 2300027281341132935774208000],
      [-77422559622441508764037152768, -107110707160802582888227799040, -37045738491580936594705612800],
      [-207396100369202475568201728, -286923386171529688346787840, -99236472365660864564428800]],
    [
      [-557929181179568150360849645568, -767063622747888944820843970560, -260312130466055996809504358400, 2300027281341132935774208000],
      [-3190709236449268854895411200, -4414205941100456743796736000, -1526714959471705608683520000],
      [-207396100369202475568201728, -286923386171529688346787840, -99236472365660864564428800]],
    [
      [-77422559622441508764037152768, -107110707160802582888227799040, -37045738491580936594705612800],
      [-207396100369202475568201728, -286923386171529688346787840, -99236472365660864564428800]],
    [[-207396100369202475568201728, -286923386171529688346787840, -99236472365660864564428800]]],
  [
    [
      [668225096506905902698696015872, 1025404282675755009809307402240, 459389375402249387105491353600, 48300572908163791651258368000],
      [-30311737746268054121506406400, -41934956440454339066068992000, -14503792114981203282493440000],
      [-4355318107753251986932236288, -6025391109602123455282544640, -2083965919678878155853004800]],
    [[-30311737746268054121506406400, -41934956440454339066068992000, -14503792114981203282493440000]],
    [[-4355318107753251986932236288, -6025391109602123455282544640, -2083965919678878155853004800]]],
  [
    [
      [72886434657956131541994176512, 100835177714538100217463439360, 34875258724198661787693875200],
      [138264066912801650378801152, 191282257447686458897858560, 66157648243773909709619200]],
    [[138264066912801650378801152, 191282257447686458897858560, 66157648243773909709619200]]],
  [[[2903545405168834657954824192, 4016927406401415636855029760, 1389310613119252103902003200]]]]

theorem pNegTD2_lit_eq : pTrim pNegTD2 = pNegTD2_lit := by decide +kernel

/-- `200^6 * (deltaY - 15)`. -/
def pDGt15_lit : Poly 4 :=
  [
  [
    [
      [5858761725440000, -9819150956800000, -10054875076000000],
      [4824322048000000, 3337118720000000],
      [-480396533760000, 433825433600000],
      [-287965184000000],
      [-18717736960000]],
    [[4824322048000000, 3337118720000000], [-293530664960000, -1735301734400000], [-38158986444800, -225589225472000]],
    [[-480396533760000, 433825433600000], [-38158986444800, -225589225472000], [-4960668237824, -29326599311360]],
    [[-287965184000000]],
    [[-18717736960000]]],
  [
    [
      [-1278565950771200, -8443077217536000, -5228535039520000],
      [2508647464960000, 1735301734400000],
      [326124170444800, 225589225472000]],
    [[2508647464960000, 1735301734400000]],
    [[326124170444800, 225589225472000]]],
  [
    [
      [-2674861038560256, -2832901772679680, -679709555137600],
      [326124170444800, 225589225472000],
      [42396142157824, 29326599311360]],
    [[326124170444800, 225589225472000]],
    [[42396142157824, 29326599311360]]],
  [[[-652248340889600, -451178450944000]]],
  [[[-42396142157824, -29326599311360]]]]

theorem pDGt15_lit_eq : pTrim (pSub pD_lit (pConst (15 * 64000000000000))) = pDGt15_lit := by
  decide +kernel

/-! ## Shared evaluation lemmas -/

private theorem deltaX_scale (c x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX (c * x1) (c * x2) (c * x3) (c * x4) (c * x5) (c * x6) =
      c ^ 3 * deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

private theorem deltaX1_t11_scale (c x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX1_t11 (c * x1) (c * x2) (c * x3) (c * x4) (c * x5) (c * x6) =
      c ^ 2 * deltaX1_t11 x1 x2 x3 x4 x5 x6 := by
  unfold deltaX1_t11; ring

structure EvalCtx (y1 y2 y3 y4 : ℝ) (t : Fin 4 → ℝ) : Prop where
  hy1 : evalPoly pY1 t = 200 * y1
  hy2 : evalPoly pY2 t = 200 * y2
  hy3 : evalPoly pY3 t = 200 * y3
  hx4 : evalPoly pX4 t = 40000 * (y4 * y4)

theorem eval_pD_lit {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx y1 y2 y3 y4 t) :
    evalPoly pD_lit t = (40000 : ℝ) ^ 3 * deltaY y1 y2 y3 y4 2 2 := by
  rw [← pD_lit_eq, evalPoly_trim]
  have hc4 : evalPoly pC4 t = 40000 * ((2 : ℝ) * 2) := by rw [pC4, evalPoly_const]; norm_num
  have hs1 : evalPoly (pSq pY1) t = 40000 * (y1 * y1) := by rw [evalPoly_pSq, h.hy1]; ring
  have hs2 : evalPoly (pSq pY2) t = 40000 * (y2 * y2) := by rw [evalPoly_pSq, h.hy2]; ring
  have hs3 : evalPoly (pSq pY3) t = 40000 * (y3 * y3) := by rw [evalPoly_pSq, h.hy3]; ring
  unfold pD; rw [evalPoly_pDeltaX, hs1, hs2, hs3, h.hx4, hc4, deltaX_scale]; rfl

theorem eval_pD1_lit {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx y1 y2 y3 y4 t) :
    evalPoly pD1_lit t = (40000 : ℝ) ^ 2 * yOfX deltaX1_t11 y1 y2 y3 y4 2 2 := by
  rw [← pD1_lit_eq, evalPoly_trim]
  have hc4 : evalPoly pC4 t = 40000 * ((2 : ℝ) * 2) := by rw [pC4, evalPoly_const]; norm_num
  have hs1 : evalPoly (pSq pY1) t = 40000 * (y1 * y1) := by rw [evalPoly_pSq, h.hy1]; ring
  have hs2 : evalPoly (pSq pY2) t = 40000 * (y2 * y2) := by rw [evalPoly_pSq, h.hy2]; ring
  have hs3 : evalPoly (pSq pY3) t = 40000 * (y3 * y3) := by rw [evalPoly_pSq, h.hy3]; ring
  unfold pD1; rw [evalPoly_pDeltaX1, hs1, hs2, hs3, h.hx4, hc4]
  have heq := deltaX1_t11_scale 40000 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2)
  unfold yOfX deltaX1_t11 at heq ⊢
  linarith

theorem eval_pDP_lit {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx y1 y2 y3 y4 t) :
    evalPoly pDP_lit t = (200 : ℝ) ^ 5 * (yOfX deltaX1_t11 y1 y2 y3 y4 2 2 * 2 * y1) := by
  rw [← pDP_lit_eq, evalPoly_trim]; unfold pDP
  rw [evalPoly_mul, evalPoly_const, evalPoly_mul, eval_pD1_lit h, h.hy1]
  push_cast; ring

theorem eval_pDPP_lit {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx y1 y2 y3 y4 t) :
    evalPoly pDPP_lit t = (200 : ℝ) ^ 4 * ((-8 : ℝ) * (y1 * y1) * (y4 * y4) +
      yOfX deltaX1_t11 y1 y2 y3 y4 2 2 * 2) := by
  rw [← pDPP_lit_eq, evalPoly_trim]; unfold pDPP
  have hs1 : evalPoly (pSq pY1) t = 40000 * (y1 * y1) := by rw [evalPoly_pSq, h.hy1]; ring
  rw [evalPoly_add, evalPoly_mul, evalPoly_const, evalPoly_mul, hs1, h.hx4,
    evalPoly_mul, evalPoly_const, eval_pD1_lit h]
  push_cast; ring

theorem eval_pMU {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx y1 y2 y3 y4 t) :
    evalPoly pMU t = (20000 : ℝ) * muY_t11 y1 y2 y3 := by
  unfold pMU
  rw [evalPoly_sub, evalPoly_sub, evalPoly_sub, evalPoly_const, evalPoly_mul, evalPoly_const,
    h.hy1, h.hy2, h.hy3]
  unfold muY_t11; push_cast; ring

theorem eval_pNegTD2_lit {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (hy1 : 0 ≤ y1)
    (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3) (h : EvalCtx y1 y2 y3 y4 t) :
    evalPoly pNegTD2_lit t = -(400 : ℝ) * (200 : ℝ) ^ 11 * yOfX taudD2numX_t11 y1 y2 y3 y4 2 2 := by
  rw [← pNegTD2_lit_eq, evalPoly_trim]; unfold pNegTD2
  have hD := eval_pD_lit h
  have hDP := eval_pDP_lit h
  have hDPP := eval_pDPP_lit h
  have hMU := eval_pMU h
  have hsq1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self hy1
  have hsq2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self hy2
  have hsq3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self hy3
  rw [evalPoly_sub, evalPoly_add, evalPoly_mul, evalPoly_const, evalPoly_mul,
    evalPoly_mul, evalPoly_pSq, evalPoly_mul, evalPoly_const, evalPoly_mul, evalPoly_mul,
    hD, hDP, hDPP, hMU]
  unfold yOfX taudD2numX_t11 mu6X_t11 deltaY
  rw [hsq1, hsq2, hsq3]
  push_cast; ring

theorem mkCtx (y1 y2 y3 y4 : ℝ) :
    EvalCtx y1 y2 y3 y4
      ![(200 * y1 - 400) / 104, (200 * y2 - 400) / 104,
        (200 * y3 - 400) / 104, (40000 * (y4 * y4) - 362404) / 250685] := by
  constructor <;>
    (simp only [pY1, pY2, pY3, pX4, evalPoly_pLin, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; push_cast; ring)

/-! ## `mainEstimate_9692636487` (**8 leaves via fast separable tensor-contraction Bernstein kernel!**) -/

private def elev1D (u : List ℤ) : List ℤ :=
  List.zipWith (· + ·) (u ++ [0]) (0 :: u)

private def elev1DN : ℕ → List ℤ → List ℤ
  | 0, u => u
  | k + 1, u => elev1DN k (elev1D u)

private def mulAff1DGo (a : ℤ) (prev : ℤ) : List ℤ → List ℤ
  | [] => [(a + 1) * prev]
  | x :: xs => (a * x + (a + 1) * prev) :: mulAff1DGo a x xs

private def mulAff1D (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (a * x) :: mulAff1DGo a x xs

private def mulAff1DN (a : ℤ) : ℕ → List ℤ → List ℤ
  | 0, u => u
  | k + 1, u => mulAff1DN a k (mulAff1D a u)

private def bernBasisRow (a m d i : ℕ) : List ℤ :=
  elev1DN (d - i) (mulAff1DN (a : ℤ) i [((m : ℤ) ^ (d - i))])

private def bernCols (a m d : ℕ) : List (List ℤ) :=
  let rows := (List.range (d + 1)).map (bernBasisRow a m d)
  (List.range (d + 1)).map (fun j => rows.map (fun r => r.getD j 0))

private def listScaleAdd {α : Type} (sc : ℤ → α → α) (add : α → α → α) (c : ℤ) :
    List α → List α → List α
  | [], acc => acc
  | xs, [] => xs.map (sc c)
  | x :: xs, a :: acc => add (sc c x) a :: listScaleAdd sc add c xs acc

private def pScaleInt : {n : ℕ} → ℤ → Poly n → Poly n
  | 0, c, x => c * x
  | n + 1, c, ps => ps.map (pScaleInt (n := n) c)

private def pScaleAdd : {n : ℕ} → ℤ → Poly n → Poly n → Poly n
  | 0, c, x, acc => c * x + acc
  | n + 1, c, xs, acc => listScaleAdd (pScaleInt (n := n)) (pAdd (n := n)) c xs acc

private def contractAxisGo {n : ℕ} : List (Poly n) → List ℤ → Poly n → Poly n
  | [], _, acc => acc
  | _, [], acc => acc
  | p :: ps, c :: cs, acc =>
    if c == 0 then contractAxisGo ps cs acc
    else contractAxisGo ps cs (pScaleAdd (n := n) c p acc)

private def contractAxis {n : ℕ} (ps : Poly (n + 1)) (col : List ℤ) : Poly n :=
  contractAxisGo ps col (pZero (n := n))

private def checkBernCols : {n : ℕ} → (Fin n → List (List ℤ)) → Poly n → Bool
  | 0, _, c => decide (0 < c)
  | n + 1, cols, p =>
    (cols 0).all (fun col =>
      checkBernCols (n := n) (fun i => cols i.succ) (contractAxis (n := n) p col))

private def fin4 {α : Type} (a0 a1 a2 a3 : α) : Fin 4 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3

private def bernCols4 (a0 m0 a1 m1 a2 m2 a3 m3 : ℕ) : Fin 4 → List (List ℤ) :=
  fin4 (bernCols a0 m0 7) (bernCols a1 m1 7) (bernCols a2 m2 7) (bernCols a3 m3 4)

private def degs4 : Fin 4 → ℕ := fin4 7 7 7 4

private theorem elev1D_length (u : List ℤ) : (elev1D u).length = u.length + 1 := by
  simp [elev1D]

private theorem elev1DN_length (k : ℕ) (u : List ℤ) : (elev1DN k u).length = u.length + k := by
  induction k generalizing u with
  | zero => simp [elev1DN]
  | succ k ih => simp [elev1DN, ih, elev1D_length]; omega

private theorem mulAff1DGo_length (a prev : ℤ) (xs : List ℤ) :
    (mulAff1DGo a prev xs).length = xs.length + 1 := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [mulAff1DGo, ih]

private theorem mulAff1D_length (a : ℤ) (u : List ℤ) (hne : u ≠ []) :
    (mulAff1D a u).length = u.length + 1 := by
  cases u with
  | nil => exact absurd rfl hne
  | cons x xs => simp [mulAff1D, mulAff1DGo_length]

private theorem mulAff1DN_length (a : ℤ) (k : ℕ) (u : List ℤ) (hne : u ≠ []) :
    (mulAff1DN a k u).length = u.length + k := by
  induction k generalizing u with
  | zero => simp [mulAff1DN]
  | succ k ih =>
    have hne' : mulAff1D a u ≠ [] := by
      cases u with
      | nil => exact absurd rfl hne
      | cons x xs => simp [mulAff1D]
    simp only [mulAff1DN, ih _ hne', mulAff1D_length a u hne]
    omega

private theorem bernBasisRow_length (a m d i : ℕ) (hi : i ≤ d) :
    (bernBasisRow a m d i).length = d + 1 := by
  unfold bernBasisRow
  rw [elev1DN_length, mulAff1DN_length _ _ _ (List.cons_ne_nil _ _)]
  simp only [List.length_singleton]
  omega

private theorem evalListUB_elev1D (s : ℝ) (u : List ℤ) :
    evalListUB (fun c : ℤ => (c : ℝ)) s (elev1D u) = evalListUB (fun c : ℤ => (c : ℝ)) s u := by
  have hzip : ∀ (x y : List ℤ), x.length = y.length →
      evalListUB (fun c : ℤ => (c : ℝ)) s (List.zipWith (· + ·) x y) =
        evalListUB (fun c : ℤ => (c : ℝ)) s x + evalListUB (fun c : ℤ => (c : ℝ)) s y := by
    intro x
    induction x with
    | nil => intro y hy; cases y <;> simp_all [evalListUB]
    | cons x0 xs ih =>
      intro y hy
      cases y with
      | nil => simp at hy
      | cons y0 ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hy
        simp only [List.zipWith_cons_cons, evalListUB, List.length_zipWith, hy, Nat.min_self,
          Int.cast_add, ih ys hy]
        ring
  have hsnoc : ∀ (v : List ℤ),
      evalListUB (fun c : ℤ => (c : ℝ)) s (v ++ [0]) =
        (1 - s) * evalListUB (fun c : ℤ => (c : ℝ)) s v := by
    intro v
    induction v with
    | nil => simp [evalListUB]
    | cons v0 vs ih => simp [List.cons_append, evalListUB, ih, pow_succ]; ring
  unfold elev1D
  rw [hzip _ _ (by simp), hsnoc]
  simp only [evalListUB, Int.cast_zero, zero_mul, zero_add]
  ring

private theorem evalListUB_elev1DN (s : ℝ) (k : ℕ) (u : List ℤ) :
    evalListUB (fun c : ℤ => (c : ℝ)) s (elev1DN k u) =
      evalListUB (fun c : ℤ => (c : ℝ)) s u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => simp only [elev1DN, ih, evalListUB_elev1D]

private theorem evalListUB_mulAff1DGo (a : ℤ) (s : ℝ) (prev : ℤ) (xs : List ℤ) :
    evalListUB (fun c : ℤ => (c : ℝ)) s (mulAff1DGo a prev xs) =
      ((a : ℝ) + 1) * (prev : ℝ) * (1 - s) ^ xs.length +
        ((a : ℝ) + s) * evalListUB (fun c : ℤ => (c : ℝ)) s xs := by
  induction xs generalizing prev with
  | nil => simp [mulAff1DGo, evalListUB]
  | cons x xs ih =>
    simp only [mulAff1DGo, evalListUB, mulAff1DGo_length, Int.cast_add, Int.cast_mul, Int.cast_one,
      ih, List.length_cons, pow_succ]
    ring

private theorem evalListUB_mulAff1D (a : ℤ) (s : ℝ) (u : List ℤ) :
    evalListUB (fun c : ℤ => (c : ℝ)) s (mulAff1D a u) =
      ((a : ℝ) + s) * evalListUB (fun c : ℤ => (c : ℝ)) s u := by
  cases u with
  | nil => simp [mulAff1D, evalListUB]
  | cons x xs =>
    simp only [mulAff1D, evalListUB, mulAff1DGo_length, Int.cast_mul,
      evalListUB_mulAff1DGo, pow_succ]
    ring

private theorem evalListUB_mulAff1DN (a : ℤ) (s : ℝ) (k : ℕ) (u : List ℤ) :
    evalListUB (fun c : ℤ => (c : ℝ)) s (mulAff1DN a k u) =
      ((a : ℝ) + s) ^ k * evalListUB (fun c : ℤ => (c : ℝ)) s u := by
  induction k generalizing u with
  | zero => simp [mulAff1DN]
  | succ k ih => simp only [mulAff1DN, ih, evalListUB_mulAff1D, pow_succ]; ring

private theorem evalListUB_bernBasisRow (a m d i : ℕ) (s : ℝ) :
    evalListUB (fun c : ℤ => (c : ℝ)) s (bernBasisRow a m d i) =
      (m : ℝ) ^ (d - i) * ((a : ℝ) + s) ^ i := by
  unfold bernBasisRow
  rw [evalListUB_elev1DN, evalListUB_mulAff1DN]
  simp [evalListUB]
  ring

private theorem evalListUB_eq_sum (s : ℝ) :
    ∀ (d : ℕ) (r : List ℤ), r.length = d + 1 →
      evalListUB (fun c : ℤ => (c : ℝ)) s r =
        ∑ j ∈ Finset.range (d + 1), (r.getD j 0 : ℝ) * (1 - s) ^ (d - j) * s ^ j
  | 0, r, hr => by
    cases r with
    | nil => simp at hr
    | cons c rs =>
      cases rs with
      | nil => simp [evalListUB]
      | cons _ _ => simp at hr
  | d + 1, r, hr => by
    cases r with
    | nil => simp at hr
    | cons c rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hr
      rw [evalListUB, hr, evalListUB_eq_sum s d rs hr, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : d + 1 - (j + 1) = d - j := by omega
      rw [hsub, pow_succ]
      ring

private theorem evalPoly_pScaleInt {n : ℕ} (c : ℤ) (p : Poly n) (x : Fin n → ℝ) :
    evalPoly (pScaleInt c p) x = (c : ℝ) * evalPoly p x := by
  induction n with
  | zero => simp [pScaleInt, evalPoly]
  | succ m ih =>
    change evalListPoly (fun q => evalPoly q (fun i => x i.succ)) (x 0) (p.map (pScaleInt (n := m) c)) =
      (c : ℝ) * evalListPoly (fun q => evalPoly q (fun i => x i.succ)) (x 0) p
    induction p with
    | nil => simp [evalListPoly]
    | cons p0 ps ihp => simp only [List.map_cons, evalListPoly, ih, ihp]; ring

private theorem evalPoly_pScaleAdd {n : ℕ} (c : ℤ) (p acc : Poly n) (x : Fin n → ℝ) :
    evalPoly (pScaleAdd c p acc) x = (c : ℝ) * evalPoly p x + evalPoly acc x := by
  cases n with
  | zero => simp [pScaleAdd, evalPoly]
  | succ m =>
    change evalListPoly (fun q => evalPoly q (fun i => x i.succ)) (x 0)
        (listScaleAdd (pScaleInt (n := m)) (pAdd (n := m)) c p acc) =
      (c : ℝ) * evalListPoly (fun q => evalPoly q (fun i => x i.succ)) (x 0) p +
        evalListPoly (fun q => evalPoly q (fun i => x i.succ)) (x 0) acc
    induction p generalizing acc with
    | nil => simp [listScaleAdd, evalListPoly]
    | cons p0 ps ihp =>
      cases acc with
      | nil =>
        have hmap : ∀ (l : List (Poly m)),
            evalListPoly (fun q => evalPoly q (fun i => x i.succ)) (x 0)
              (l.map (pScaleInt (n := m) c)) =
              (c : ℝ) * evalListPoly (fun q => evalPoly q (fun i => x i.succ)) (x 0) l := by
          intro l
          induction l with
          | nil => simp [evalListPoly]
          | cons q qs ihq => simp only [List.map_cons, evalListPoly, evalPoly_pScaleInt, ihq]; ring
        simp only [listScaleAdd, evalListPoly, List.map_cons, evalPoly_pScaleInt, hmap]
        ring
      | cons a0 as =>
        simp only [listScaleAdd, evalListPoly, evalPoly_add, evalPoly_pScaleInt, ihp as]
        ring

private theorem evalPoly_contractAxisGo {n : ℕ} (x : Fin n → ℝ) :
    ∀ (ps : List (Poly n)) (col : List ℤ) (acc : Poly n), ps.length ≤ col.length →
      evalPoly (contractAxisGo ps col acc) x =
        evalPoly acc x + ∑ i ∈ Finset.range ps.length,
          (col.getD i 0 : ℝ) * evalPoly (ps.getD i (pZero (n := n))) x
  | [], _, acc, _ => by simp [contractAxisGo]
  | _ :: _, [], _, hlen => by simp at hlen
  | p :: ps, c :: cs, acc, hlen => by
    simp only [List.length_cons] at hlen
    have hlen' : ps.length ≤ cs.length := by omega
    rw [contractAxisGo]
    split_ifs with hc
    · have hc0 : c = 0 := beq_iff_eq.mp hc
      subst hc0
      rw [evalPoly_contractAxisGo x ps cs acc hlen', List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, Int.cast_zero, zero_mul, add_zero]
    · rw [evalPoly_contractAxisGo x ps cs (pScaleAdd c p acc) hlen', evalPoly_pScaleAdd,
        List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      ring

private theorem evalPoly_contractAxis {n : ℕ} (ps : Poly (n + 1)) (col : List ℤ) (x : Fin n → ℝ)
    (hlen : ps.length ≤ col.length) :
    evalPoly (contractAxis ps col) x =
      ∑ i ∈ Finset.range ps.length,
        (col.getD i 0 : ℝ) * evalPoly (ps.getD i (pZero (n := n))) x := by
  unfold contractAxis
  rw [evalPoly_contractAxisGo x ps col (pZero (n := n)) hlen, evalPoly_zero, zero_add]

private theorem evalListPoly_eq_sum {α : Type} (ev : α → ℝ) (z : α) (t : ℝ) (ps : List α) :
    evalListPoly ev t ps = ∑ i ∈ Finset.range ps.length, t ^ i * ev (ps.getD i z) := by
  induction ps with
  | nil => simp [evalListPoly]
  | cons p ps ih =>
    rw [evalListPoly, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, one_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]; ring

private theorem contractAxis_pDegsOK {n : ℕ} (degs : Fin n → ℕ) (ps : Poly (n + 1))
    (col : List ℤ) (h : ps.all (pDegsOK degs) = true) :
    pDegsOK degs (contractAxis ps col) = true := by
  have hzero : pDegsOK degs (pZero (n := n)) = true := by
    cases n with
    | zero => rfl
    | succ m => simp [pZero, pDegsOK]
  have hscale : ∀ (k : ℕ) (d : Fin k → ℕ) (c : ℤ) (q : Poly k),
      pDegsOK d q = true → pDegsOK d (pScaleInt c q) = true := by
    intro k
    induction k with
    | zero => intro _ _ _ _; rfl
    | succ m ih =>
      intro d c q hq
      simp only [pScaleInt, pDegsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.length_map, List.mem_map] at hq ⊢
      exact ⟨hq.1, fun a ⟨b, hb, hba⟩ => hba ▸ ih _ c b (hq.2 b hb)⟩
  have hadd : ∀ (k : ℕ) (d : Fin k → ℕ) (u v : Poly k),
      pDegsOK d u = true → pDegsOK d v = true → pDegsOK d (pAdd u v) = true := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _; rfl
    | succ m ih =>
      intro d u v hu hv
      simp only [pAdd, pDegsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hu hv ⊢
      have hlist : ∀ (a b : List (Poly m)),
          a.length - 1 ≤ d 0 → b.length - 1 ≤ d 0 →
          (∀ x ∈ a, pDegsOK (fun i => d i.succ) x = true) →
          (∀ y ∈ b, pDegsOK (fun i => d i.succ) y = true) →
          (listAdd pAdd a b).length - 1 ≤ d 0 ∧
            ∀ z ∈ listAdd pAdd a b, pDegsOK (fun i => d i.succ) z = true := by
        intro a
        induction a with
        | nil => intro b _ hb _ hbm; exact ⟨hb, hbm⟩
        | cons a0 as iha =>
          intro b ha hb ham hbm
          cases b with
          | nil => exact ⟨ha, ham⟩
          | cons b0 bs =>
            simp only [listAdd]
            have hlen : ∀ (l1 l2 : List (Poly m)), (listAdd pAdd l1 l2).length = max l1.length l2.length := by
              intro l1; induction l1 with
              | nil => intro l2; simp [listAdd]
              | cons _ l1s ih1 => intro l2; cases l2 with
                | nil => simp [listAdd]
                | cons _ l2s => simp [listAdd, ih1]
            refine ⟨by rw [List.length_cons, hlen]; simp only [List.length_cons] at ha hb; omega, ?_⟩
            intro z hz
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact ih _ a0 b0 (ham a0 (List.mem_cons_self ..)) (hbm b0 (List.mem_cons_self ..))
            · exact (iha bs (by simp at ha; omega) (by simp at hb; omega)
                (fun x hx => ham x (List.mem_cons_of_mem _ hx))
                (fun y hy => hbm y (List.mem_cons_of_mem _ hy))).2 z hz
      have hres := hlist u v hu.1 hv.1 hu.2 hv.2
      exact ⟨decide_eq_true hres.1, hres.2⟩
  have hsadd : ∀ (c : ℤ) (q acc : Poly n),
      pDegsOK degs q = true → pDegsOK degs acc = true →
        pDegsOK degs (pScaleAdd c q acc) = true := by
    intro c q acc hq hacc
    cases n with
    | zero => rfl
    | succ m =>
      simp only [pScaleAdd, pDegsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hq hacc ⊢
      have hl : ∀ (a b : List (Poly m)),
          a.length - 1 ≤ degs 0 → b.length - 1 ≤ degs 0 →
          (∀ x ∈ a, pDegsOK (fun i => degs i.succ) x = true) →
          (∀ y ∈ b, pDegsOK (fun i => degs i.succ) y = true) →
          (listScaleAdd (pScaleInt (n := m)) (pAdd (n := m)) c a b).length - 1 ≤ degs 0 ∧
            ∀ z ∈ listScaleAdd (pScaleInt (n := m)) (pAdd (n := m)) c a b,
              pDegsOK (fun i => degs i.succ) z = true := by
        intro a
        induction a with
        | nil => intro b _ hb _ hbm; exact ⟨hb, hbm⟩
        | cons a0 as iha =>
          intro b ha hb ham hbm
          cases b with
          | nil =>
            simp only [listScaleAdd, List.length_map, List.mem_map]
            exact ⟨ha, fun z ⟨x, hx, hxz⟩ => hxz ▸ hscale m _ c x (ham x hx)⟩
          | cons b0 bs =>
            have hlen : ∀ (l1 l2 : List (Poly m)),
                (listScaleAdd (pScaleInt (n := m)) (pAdd (n := m)) c l1 l2).length = max l1.length l2.length := by
              intro l1; induction l1 with
              | nil => intro l2; simp [listScaleAdd]
              | cons _ l1s ih1 => intro l2; cases l2 with
                | nil => simp [listScaleAdd]
                | cons _ l2s => simp [listScaleAdd, ih1]
            simp only [listScaleAdd]
            refine ⟨by rw [List.length_cons, hlen]; simp only [List.length_cons] at ha hb; omega, ?_⟩
            intro z hz
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact hadd m _ _ _ (hscale m _ c a0 (ham a0 (List.mem_cons_self ..)))
                (hbm b0 (List.mem_cons_self ..))
            · exact (iha bs (by simp at ha; omega) (by simp at hb; omega)
                (fun x hx => ham x (List.mem_cons_of_mem _ hx))
                (fun y hy => hbm y (List.mem_cons_of_mem _ hy))).2 z hz
      have hres := hl q acc hq.1 hacc.1 hq.2 hacc.2
      exact ⟨decide_eq_true hres.1, hres.2⟩
  have hgo : ∀ (l : List (Poly n)) (cs : List ℤ) (acc : Poly n),
      l.all (pDegsOK degs) = true → pDegsOK degs acc = true →
      pDegsOK degs (contractAxisGo l cs acc) = true := by
    intro l
    induction l with
    | nil => intro _ acc _ hacc; exact hacc
    | cons q qs ih =>
      intro cs acc hq hacc
      cases cs with
      | nil => exact hacc
      | cons c cs' =>
        simp only [List.all_cons, Bool.and_eq_true] at hq
        rw [contractAxisGo]
        split_ifs
        · exact ih cs' acc hq.2 hacc
        · exact ih cs' (pScaleAdd c q acc) hq.2 (hsadd c q acc hq.1 hacc)
  exact hgo ps col (pZero (n := n)) h hzero

private theorem checkBernCols_sound :
    ∀ {n : ℕ} (box : Fin n → ℕ × ℕ) (degs : Fin n → ℕ) (p : Poly n),
      pDegsOK degs p = true →
      (∀ i, (box i).2 ≠ 0) →
      checkBernCols (fun i => bernCols (box i).1 (box i).2 (degs i)) p = true →
      ∀ (x : Fin n → ℝ),
        (∀ i, ((box i).1 : ℝ) / (box i).2 ≤ x i ∧ x i ≤ ((box i).1 + 1 : ℝ) / (box i).2) →
        0 < evalPoly p x
  | 0, _, _, c, _, _, hchk, _, _ => by
    simp only [checkBernCols, decide_eq_true_eq] at hchk
    simp only [evalPoly]
    exact Int.cast_pos.mpr hchk
  | n + 1, box, degs, ps, hdeg, hm, hchk, x, hx => by
    simp only [pDegsOK, Bool.and_eq_true, decide_eq_true_eq] at hdeg
    simp only [checkBernCols, List.all_eq_true] at hchk
    set a0 := (box 0).1
    set m0 := (box 0).2
    set d0 := degs 0
    have hm0 : m0 ≠ 0 := hm 0
    have hm0R : (0 : ℝ) < (m0 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    set s0 : ℝ := (m0 : ℝ) * x 0 - (a0 : ℝ)
    have hs0_lo : 0 ≤ s0 := by
      have h1 := (div_le_iff₀ hm0R).mp (hx 0).1
      dsimp [s0]; linarith
    have hs0_hi : s0 ≤ 1 := by
      have h2 := (le_div_iff₀ hm0R).mp (hx 0).2
      dsimp [s0]; linarith
    have hx0_eq : x 0 = ((a0 : ℝ) + s0) / (m0 : ℝ) := by
      have hm0ne : (m0 : ℝ) ≠ 0 := ne_of_gt hm0R
      dsimp [s0]; field_simp [hm0ne]; ring
    have hps_le : ps.length ≤ d0 + 1 := by omega
    -- Each slice j ∈ 0..d0 gives a strictly positive contracted polynomial at x.succ
    have hcol_pos : ∀ j < d0 + 1,
        0 < evalPoly (contractAxis ps ((bernCols a0 m0 d0).getD j [])) (fun i => x i.succ) := by
      intro j hj
      have hj_mem : (bernCols a0 m0 d0).getD j [] ∈ bernCols a0 m0 d0 := by
        have hlen : (bernCols a0 m0 d0).length = d0 + 1 := by simp [bernCols]
        have hj' : j < (bernCols a0 m0 d0).length := hlen ▸ hj
        rw [List.getD_eq_getElem _ _ hj']
        exact List.getElem_mem hj'
      have hsub := hchk _ hj_mem
      exact checkBernCols_sound (fun i => box i.succ) (fun i => degs i.succ)
        (contractAxis ps ((bernCols a0 m0 d0).getD j []))
        (contractAxis_pDegsOK _ ps _ hdeg.2) (fun i => hm i.succ) hsub
        (fun i => x i.succ) (fun i => hx i.succ)
    -- Express m0^d0 * evalPoly ps x as the Bernstein linear combination of the slices
    have hcol_len : ∀ j < d0 + 1, ((bernCols a0 m0 d0).getD j []).length = d0 + 1 := by
      intro j hj
      have hlen : (bernCols a0 m0 d0).length = d0 + 1 := by simp [bernCols]
      rw [List.getD_eq_getElem _ _ (hlen ▸ hj)]
      simp [bernCols]
    have hcol_entry : ∀ j < d0 + 1, ∀ i < d0 + 1,
        ((bernCols a0 m0 d0).getD j []).getD i 0 = (bernBasisRow a0 m0 d0 i).getD j 0 := by
      intro j hj i hi
      have h1 : (bernCols a0 m0 d0).getD j [] =
          ((List.range (d0 + 1)).map (bernBasisRow a0 m0 d0)).map (fun r => r.getD j 0) := by
        rw [List.getD_eq_getElem _ _ (by simp [bernCols, hj])]
        simp [bernCols]
      rw [h1, List.getD_eq_getElem _ _ (by simp [hi])]
      simp
    have hcomb : (m0 : ℝ) ^ d0 * evalPoly ps x =
        ∑ j ∈ Finset.range (d0 + 1),
          (1 - s0) ^ (d0 - j) * s0 ^ j *
            evalPoly (contractAxis ps ((bernCols a0 m0 d0).getD j [])) (fun i => x i.succ) := by
      simp only [evalPoly]
      rw [evalListPoly_eq_sum _ (pZero (n := n)), Finset.mul_sum]
      have hstep1 :
          ∑ i ∈ Finset.range ps.length, (m0 : ℝ) ^ d0 * (x 0 ^ i * evalPoly (ps.getD i (pZero (n := n))) (fun k => x k.succ)) =
          ∑ i ∈ Finset.range ps.length,
            (∑ j ∈ Finset.range (d0 + 1),
              ((bernBasisRow a0 m0 d0 i).getD j 0 : ℝ) * (1 - s0) ^ (d0 - j) * s0 ^ j) *
            evalPoly (ps.getD i (pZero (n := n))) (fun k => x k.succ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hid : i ≤ d0 := by simp only [Finset.mem_range] at hi; omega
        rw [← evalListUB_eq_sum s0 d0 _ (bernBasisRow_length a0 m0 d0 i hid),
          evalListUB_bernBasisRow, hx0_eq, div_pow]
        have hm0ne : (m0 : ℝ) ≠ 0 := ne_of_gt hm0R
        have hpow : (m0 : ℝ) ^ d0 = (m0 : ℝ) ^ (d0 - i) * (m0 : ℝ) ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hid]
        rw [hpow]
        field_simp [hm0ne]
      rw [hstep1]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < d0 + 1 := Finset.mem_range.mp hj
      rw [evalPoly_contractAxis ps _ _ (by rw [hcol_len j hj']; exact hps_le), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < d0 + 1 := by simp only [Finset.mem_range] at hi; omega
      rw [hcol_entry j hj' i hi']
      ring
    -- Every term in the sum is ≥ 0, and at least one (j = 0 if s0 = 0, j = d0 if s0 > 0) is > 0
    have hsum_pos :
        0 < ∑ j ∈ Finset.range (d0 + 1),
          (1 - s0) ^ (d0 - j) * s0 ^ j *
            evalPoly (contractAxis ps ((bernCols a0 m0 d0).getD j [])) (fun i => x i.succ) := by
      refine Finset.sum_pos' (fun j hj => ?_) ?_
      · have hj' : j < d0 + 1 := Finset.mem_range.mp hj
        exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hs0_lo _))
          (hcol_pos j hj').le
      · rcases eq_or_lt_of_le hs0_lo with hs0_eq | hs0_gt
        · refine ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ d0), ?_⟩
          rw [← hs0_eq]
          simp only [sub_zero, one_pow, pow_zero, mul_one, one_mul]
          exact hcol_pos 0 (Nat.zero_lt_succ d0)
        · refine ⟨d0, Finset.mem_range.mpr (Nat.lt_succ_self d0), ?_⟩
          simp only [Nat.sub_self, pow_zero, one_mul]
          exact mul_pos (pow_pos hs0_gt d0) (hcol_pos d0 (Nat.lt_succ_self d0))
    rw [← hcomb] at hsum_pos
    exact pos_of_mul_pos_right hsum_pos (pow_nonneg hm0R.le d0)

private def mkCombPoly (s0 s1 : ℕ) : Poly 4 :=
  if s1 == 0 then pNegTD2_lit else pAdd (pScale s0 pNegTD2_lit) (pScale s1 pDGt15_lit)

private def checkSlice4 (a0 m0 a1 m1 a2 m2 a3 m3 : ℕ) (s0 s1 lo hi : ℕ) : Bool :=
  let p := mkCombPoly s0 s1
  let cols0 := ((bernCols a0 m0 7).drop lo).take (hi - lo)
  let rest : Fin 3 → List (List ℤ) := fun i =>
    match i with
    | ⟨0, _⟩ => bernCols a1 m1 7
    | ⟨1, _⟩ => bernCols a2 m2 7
    | ⟨2, _⟩ => bernCols a3 m3 4
  cols0.all (fun col => checkBernCols (n := 3) rest (contractAxis (n := 3) p col))

private theorem checkBernCols4_of_halves (a0 m0 a1 m1 a2 m2 a3 m3 s0 s1 : ℕ)
    (hsplit : bernCols a0 m0 7 =
      ((bernCols a0 m0 7).drop 0).take 4 ++ ((bernCols a0 m0 7).drop 4).take 4)
    (h1 : checkSlice4 a0 m0 a1 m1 a2 m2 a3 m3 s0 s1 0 4 = true)
    (h2 : checkSlice4 a0 m0 a1 m1 a2 m2 a3 m3 s0 s1 4 8 = true) :
    checkBernCols (bernCols4 a0 m0 a1 m1 a2 m2 a3 m3) (mkCombPoly s0 s1) = true := by
  unfold checkBernCols bernCols4 fin4
  change (bernCols a0 m0 7).all _ = true
  rw [hsplit, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

private theorem bernCols_split_01 :
    bernCols 0 1 7 = ((bernCols 0 1 7).drop 0).take 4 ++ ((bernCols 0 1 7).drop 4).take 4 := by
  decide +kernel
private theorem bernCols_split_02 :
    bernCols 0 2 7 = ((bernCols 0 2 7).drop 0).take 4 ++ ((bernCols 0 2 7).drop 4).take 4 := by
  decide +kernel
private theorem bernCols_split_12 :
    bernCols 1 2 7 = ((bernCols 1 2 7).drop 0).take 4 ++ ((bernCols 1 2 7).drop 4).take 4 := by
  decide +kernel

private theorem pNegTD2_degs : pDegsOK degs4 pNegTD2_lit = true := by decide +kernel
private theorem pDGt15_degs : pDegsOK degs4 pDGt15_lit = true := by decide +kernel

private theorem mkCombPoly_degs (s0 s1 : ℕ) : pDegsOK degs4 (mkCombPoly s0 s1) = true := by
  unfold mkCombPoly
  split_ifs
  · exact pNegTD2_degs
  · have hsc : ∀ {k : ℕ} (d : Fin k → ℕ) (c : ℕ) (q : Poly k),
        pDegsOK d q = true → pDegsOK d (pScale c q) = true := by
      intro k; induction k with
      | zero => intro _ _ _ _; rfl
      | succ m ih =>
        intro d c q hq
        simp only [pScale, pDegsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.length_map, List.mem_map] at hq ⊢
        exact ⟨hq.1, fun a ⟨b, hb, hba⟩ => hba ▸ ih _ c b (hq.2 b hb)⟩
    have hadd : ∀ {k : ℕ} (d : Fin k → ℕ) (u v : Poly k),
        pDegsOK d u = true → pDegsOK d v = true → pDegsOK d (pAdd u v) = true := by
      intro k; induction k with
      | zero => intro _ _ _ _ _; rfl
      | succ m ih =>
        intro d u v hu hv
        simp only [pAdd, pDegsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hu hv ⊢
        have hl : ∀ (a b : List (Poly m)),
            a.length - 1 ≤ d 0 → b.length - 1 ≤ d 0 →
            (∀ x ∈ a, pDegsOK (fun i => d i.succ) x = true) →
            (∀ y ∈ b, pDegsOK (fun i => d i.succ) y = true) →
            (listAdd pAdd a b).length - 1 ≤ d 0 ∧
              ∀ z ∈ listAdd pAdd a b, pDegsOK (fun i => d i.succ) z = true := by
          intro a; induction a with
          | nil => intro b _ hb _ hbm; exact ⟨hb, hbm⟩
          | cons a0 as iha =>
            intro b ha hb ham hbm
            cases b with
            | nil => exact ⟨ha, ham⟩
            | cons b0 bs =>
              have hlen : ∀ (l1 l2 : List (Poly m)), (listAdd pAdd l1 l2).length = max l1.length l2.length := by
                intro l1; induction l1 with
                | nil => intro l2; simp [listAdd]
                | cons _ l1s ih1 => intro l2; cases l2 with
                  | nil => simp [listAdd]
                  | cons _ l2s => simp [listAdd, ih1]
              simp only [listAdd]
              refine ⟨by rw [List.length_cons, hlen]; simp only [List.length_cons] at ha hb; omega, ?_⟩
              intro z hz; simp only [List.mem_cons] at hz
              rcases hz with rfl | hz
              · exact ih _ a0 b0 (ham a0 (List.mem_cons_self ..)) (hbm b0 (List.mem_cons_self ..))
              · exact (iha bs (by simp at ha; omega) (by simp at hb; omega)
                  (fun x hx => ham x (List.mem_cons_of_mem _ hx))
                  (fun y hy => hbm y (List.mem_cons_of_mem _ hy))).2 z hz
        have hres := hl u v hu.1 hv.1 hu.2 hv.2
        exact ⟨decide_eq_true hres.1, hres.2⟩
    exact hadd degs4 _ _ (hsc degs4 s0 _ pNegTD2_degs) (hsc degs4 s1 _ pDGt15_degs)

private theorem p969_l1a : checkSlice4 0 1 0 1 0 1 0 4 4 6681489865281135 0 4 = true := by decide +kernel
private theorem p969_l1b : checkSlice4 0 1 0 1 0 1 0 4 4 6681489865281135 4 8 = true := by decide +kernel
private theorem p969_l2a : checkSlice4 0 1 0 1 0 1 1 4 8 18003527961914189 0 4 = true := by decide +kernel
private theorem p969_l2b : checkSlice4 0 1 0 1 0 1 1 4 8 18003527961914189 4 8 = true := by decide +kernel
private theorem p969_l3a : checkSlice4 0 2 0 1 0 1 1 2 8 5122760093705197 0 4 = true := by decide +kernel
private theorem p969_l3b : checkSlice4 0 2 0 1 0 1 1 2 8 5122760093705197 4 8 = true := by decide +kernel
private theorem p969_l4a : checkSlice4 1 2 0 2 0 1 1 2 128 166967611471674291 0 4 = true := by decide +kernel
private theorem p969_l4b : checkSlice4 1 2 0 2 0 1 1 2 128 166967611471674291 4 8 = true := by decide +kernel
private theorem p969_l5a : checkSlice4 1 2 1 2 0 2 1 2 2048 2671481783546788651 0 4 = true := by decide +kernel
private theorem p969_l5b : checkSlice4 1 2 1 2 0 2 1 2 2048 2671481783546788651 4 8 = true := by decide +kernel
private theorem p969_l6a : checkSlice4 1 2 1 2 1 2 4 8 32768 70405586697111506569 0 4 = true := by decide +kernel
private theorem p969_l6b : checkSlice4 1 2 1 2 1 2 4 8 32768 70405586697111506569 4 8 = true := by decide +kernel
private theorem p969_l7a : checkSlice4 1 2 1 2 1 2 5 8 32768 68279889745213710147 0 4 = true := by decide +kernel
private theorem p969_l7b : checkSlice4 1 2 1 2 1 2 5 8 32768 68279889745213710147 4 8 = true := by decide +kernel
private theorem p969_l8a : checkSlice4 1 2 1 2 1 2 3 4 1 0 0 4 = true := by decide +kernel
private theorem p969_l8b : checkSlice4 1 2 1 2 1 2 3 4 1 0 4 8 = true := by decide +kernel

private theorem evalPoly_pScale_local {n : ℕ} (k : ℕ) (p : Poly n) (x : Fin n → ℝ) :
    evalPoly (pScale k p) x = (k : ℝ) * evalPoly p x := by
  induction n with
  | zero => simp [pScale, evalPoly]
  | succ m ih =>
    change evalListPoly (fun q => evalPoly q (fun i => x i.succ)) (x 0) (p.map (pScale (n := m) k)) =
      (k : ℝ) * evalListPoly (fun q => evalPoly q (fun i => x i.succ)) (x 0) p
    induction p with
    | nil => simp [evalListPoly]
    | cons p0 ps ihp => simp only [List.map_cons, evalListPoly, ih, ihp]; ring

private theorem disj_of_mkCombPoly {s0 s1 : ℕ} {t : Fin 4 → ℝ}
    (hpos : 0 < evalPoly (mkCombPoly s0 s1) t) :
    0 < evalPoly pNegTD2_lit t ∨ 0 < evalPoly pDGt15_lit t := by
  unfold mkCombPoly at hpos
  split_ifs at hpos
  · exact Or.inl hpos
  · rw [evalPoly_add, evalPoly_pScale_local, evalPoly_pScale_local] at hpos
    by_contra h
    push Not at h
    have h1 : (s0 : ℝ) * evalPoly pNegTD2_lit t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.1
    have h2 : (s1 : ℝ) * evalPoly pDGt15_lit t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.2
    linarith

private theorem p969_cover (t : Fin 4 → ℝ) (ht : ∀ i : Fin 4, 0 ≤ t i ∧ t i ≤ 1) :
    0 < evalPoly pNegTD2_lit t ∨ 0 < evalPoly pDGt15_lit t := by
  have ht0 := ht 0; have ht1 := ht 1; have ht2 := ht 2; have ht3 := ht 3
  have runLeaf : ∀ (a0 m0 a1 m1 a2 m2 a3 m3 s0 s1 : ℕ),
      m0 ≠ 0 → m1 ≠ 0 → m2 ≠ 0 → m3 ≠ 0 →
      checkBernCols (bernCols4 a0 m0 a1 m1 a2 m2 a3 m3) (mkCombPoly s0 s1) = true →
      ((a0 : ℝ) / m0 ≤ t 0 ∧ t 0 ≤ ((a0 : ℝ) + 1) / m0) →
      ((a1 : ℝ) / m1 ≤ t 1 ∧ t 1 ≤ ((a1 : ℝ) + 1) / m1) →
      ((a2 : ℝ) / m2 ≤ t 2 ∧ t 2 ≤ ((a2 : ℝ) + 1) / m2) →
      ((a3 : ℝ) / m3 ≤ t 3 ∧ t 3 ≤ ((a3 : ℝ) + 1) / m3) →
      0 < evalPoly pNegTD2_lit t ∨ 0 < evalPoly pDGt15_lit t := by
    intro a0 m0 a1 m1 a2 m2 a3 m3 s0 s1 hm0 hm1 hm2 hm3 hchk h0 h1 h2 h3
    refine disj_of_mkCombPoly (checkBernCols_sound (fin4 (a0, m0) (a1, m1) (a2, m2) (a3, m3))
      degs4 (mkCombPoly s0 s1) (mkCombPoly_degs s0 s1)
      (fun i => by fin_cases i <;> assumption) ?_ t
      (fun i => by fin_cases i <;> simpa [fin4] using (by assumption)))
    exact hchk
  rcases le_or_gt (t 3) (1 / 2 : ℝ) with h3_lo | h3_hi
  · rcases le_or_gt (t 3) (1 / 4 : ℝ) with h3_0 | h3_1
    · exact runLeaf 0 1 0 1 0 1 0 4 4 6681489865281135 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (checkBernCols4_of_halves _ _ _ _ _ _ _ _ _ _ bernCols_split_01 p969_l1a p969_l1b)
        (by norm_num; exact ht0) (by norm_num; exact ht1) (by norm_num; exact ht2)
        ⟨by norm_num; linarith, by norm_num; linarith⟩
    · exact runLeaf 0 1 0 1 0 1 1 4 8 18003527961914189 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (checkBernCols4_of_halves _ _ _ _ _ _ _ _ _ _ bernCols_split_01 p969_l2a p969_l2b)
        (by norm_num; exact ht0) (by norm_num; exact ht1) (by norm_num; exact ht2)
        ⟨by norm_num; linarith, by norm_num; linarith⟩
  · rcases le_or_gt (t 0) (1 / 2 : ℝ) with h0_lo | h0_hi
    · exact runLeaf 0 2 0 1 0 1 1 2 8 5122760093705197 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (checkBernCols4_of_halves _ _ _ _ _ _ _ _ _ _ bernCols_split_02 p969_l3a p969_l3b)
        ⟨by norm_num; linarith, by norm_num; linarith⟩ (by norm_num; exact ht1) (by norm_num; exact ht2)
        ⟨by norm_num; linarith, by norm_num; linarith⟩
    · rcases le_or_gt (t 1) (1 / 2 : ℝ) with h1_lo | h1_hi
      · exact runLeaf 1 2 0 2 0 1 1 2 128 166967611471674291 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (checkBernCols4_of_halves _ _ _ _ _ _ _ _ _ _ bernCols_split_12 p969_l4a p969_l4b)
          ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩
          (by norm_num; exact ht2) ⟨by norm_num; linarith, by norm_num; linarith⟩
      · rcases le_or_gt (t 2) (1 / 2 : ℝ) with h2_lo | h2_hi
        · exact runLeaf 1 2 1 2 0 2 1 2 2048 2671481783546788651 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (checkBernCols4_of_halves _ _ _ _ _ _ _ _ _ _ bernCols_split_12 p969_l5a p969_l5b)
            ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩
            ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩
        · rcases le_or_gt (t 3) (3 / 4 : ℝ) with h3_mid | h3_top
          · rcases le_or_gt (t 3) (5 / 8 : ℝ) with h3_a | h3_b
            · exact runLeaf 1 2 1 2 1 2 4 8 32768 70405586697111506569 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (checkBernCols4_of_halves _ _ _ _ _ _ _ _ _ _ bernCols_split_12 p969_l6a p969_l6b)
                ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩
                ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩
            · exact runLeaf 1 2 1 2 1 2 5 8 32768 68279889745213710147 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (checkBernCols4_of_halves _ _ _ _ _ _ _ _ _ _ bernCols_split_12 p969_l7a p969_l7b)
                ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩
                ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩
          · exact runLeaf 1 2 1 2 1 2 3 4 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (checkBernCols4_of_halves _ _ _ _ _ _ _ _ _ _ bernCols_split_12 p969_l8a p969_l8b)
              ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩
              ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩

theorem mainEstimate_9692636487_proved : mainEstimate_9692636487 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy5 : y5 = 2 := le_antisymm h5h h5l
  have hy6 : y6 = 2 := le_antisymm h6h h6l
  subst hy5; subst hy6
  have hx4 : (9.0601 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 15.327225 := ⟨by nlinarith, by nlinarith⟩
  let t : Fin 4 → ℝ :=
    ![(200 * y1 - 400) / 104, (200 * y2 - 400) / 104,
      (200 * y3 - 400) / 104, (40000 * (y4 * y4) - 362404) / 250685]
  have ht : ∀ i : Fin 4, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> dsimp [t] <;> constructor <;>
      linarith [h1l, h1h, h2l, h2h, h3l, h3h, hx4.1, hx4.2]
  have hctx : EvalCtx y1 y2 y3 y4 t := mkCtx y1 y2 y3 y4
  rcases p969_cover t ht with hpos | hpos
  · left; left
    rw [eval_pNegTD2_lit (by linarith) (by linarith) (by linarith) hctx] at hpos
    linarith
  · right
    rw [← pDGt15_lit_eq, evalPoly_trim, evalPoly_sub, evalPoly_const, eval_pD_lit hctx] at hpos
    push_cast at hpos
    linarith

end Kepler.Nli.Engines.BernPoly.Taud969
