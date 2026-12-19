import VerifiedTalmud.Catalog
/-! 112b:4–5, 112b:6–8, 112b:15, 112b:16. Separate full outside liability from Rabbi Shimon’s lesser prohibition. A burnt or peace offering can come independently of completion of the owner’s purification. For the outside offering test, distinguish flesh not destined for the altar from preparatory acts lacking finality. The passage also lists separate personal disqualifications. In the period permitting private altars, a private offering dedicated to the Tabernacle must still go there even where the contrary act incurs no penalty. The first coordinate tracks public-altar formalities including northern slaughter where required. The second records whether a meal offering is possible under his qualification over the page. -/
namespace Talmud.ReadinessAndAltarLocation
open Catalog

def paragraph4 : List String := ["מחוסר", "זמן", "בין", "בגופו", "בין", "בבעליו"]
def paragraph5 : List String := ["איזהו", "מחוסר", "זמן", "בבעליו", "הזב", "והזבה", "והיולדת", "והמצורע", "שהקריבו", "חטאתם", "ואשמם", "בחוץ", "פטורין", "עולותיהן", "ושלמיהן", "בחוץ", "חייבין"]
def paragraph6 : List String := ["המעלה", "מבשר", "חטאת", "מבשר", "אשם", "מבשר", "קדשי", "קדשים", "מבשר", "קדשים", "קלים", "ומותר", "העומר", "ושתי", "הלחם", "ולחם", "הפנים", "ושירי", "מנחות"]
def paragraph7 : List String := ["והיוצק", "והפותת", "והבולל", "והמולח", "והמניף", "והמגיש", "והמסדר", "את", "השולחן", "והמטיב", "את", "הנרות", "והקומץ", "והמקבל", "דמים", "בחוץ", "פטור"]
def paragraph8 : List String := ["ואין", "חייבין", "עליו", "לא", "משום", "זרות", "ולא", "משום", "טומאה", "ולא", "משום", "מחוסר", "בגדים", "ולא", "משום", "[שלא]", "רחוץ", "ידים", "ורגלים"]
def paragraph15 : List String := ["ואלו", "קדשים", "קרבין", "במשכן", "קדשים", "שהוקדשו", "למשכן", "קרבנות", "ציבור", "קרבין", "במשכן", "וקרבנות", "היחיד", "בבמה", "קרבנות", "היחיד", "שהוקדשו", "למשכן", "יקריבו", "במשכן", "ואם", "הקריבן", "בבמה", "פטור"]
def paragraph16 : List String := ["ומה", "בין", "במת", "יחיד", "לבמת", "ציבור", "סמיכה", "ושחיטת", "צפון"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph15 ++ paragraph16
def context112bp3 : List String := ["אותו", "ואת", "בנו", "ומחוסר", "זמן", "פטור", "ר\"ש", "אומר", "הרי", "זה", "בלא", "תעשה", "שר\"ש", "אומר", "כל", "שהוא", "ראוי", "לבא", "לאחר", "זמן", "ה\"ז", "בלא", "תעשה", "ואין", "בו", "כרת", "וחכ\"א", "כל", "שאין", "בו", "כרת", "אין", "בו", "לא", "תעשה"]
def context113ap1 : List String := ["ומתן", "סביב", "ותנופה", "והגשה", "ר\"י", "אומר", "אין", "מנחה", "בבמה", "וכיהון", "ובגדי", "שרת", "וכלי", "שרת", "וריח", "ניחוח", "ומחיצה", "לדמים", "וריחוץ", "ידים", "ורגלים"]
def outside (ownerReady voluntary : Bool) := ownerReady || voluntary
def completedService (altarPart finalAct : Bool) := altarPart && finalAct
def permitted (communal dedicated privateAltar : Bool) := !privateAltar || (!communal && !dedicated)
def mealRules (judah privateAltar : Bool) := (!privateAltar,!(judah && privateAltar))
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context112bp3.drop 12).take 8 = ["שר\"ש", "אומר", "כל", "שהוא", "ראוי", "לבא", "לאחר", "זמן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context113ap1.drop 4).take 5 = ["ר\"י", "אומר", "אין", "מנחה", "בבמה"]) else
  false

theorem ownersTime  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 4 = ["בין", "בגופו", "בין", "בבעליו"] ∧
     (words.drop 19).take 4 = ["עולותיהן", "ושלמיהן", "בחוץ", "חייבין"]) ∧
    (outside false false = false ∧ outside false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem preparation  :
    ((words.drop 31).take 3 = ["מבשר", "קדשים", "קלים"] ∧
     (words.drop 55).take 4 = ["והמקבל", "דמים", "בחוץ", "פטור"] ∧
     (words.drop 68).take 4 = ["ולא", "משום", "מחוסר", "בגדים"]) ∧
    (completedService false true = false ∧ completedService true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem designation  :
    ((words.drop 92).take 4 = ["קרבנות", "היחיד", "שהוקדשו", "למשכן"]) ∧
    (permitted false false true = true ∧ permitted false true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem altarDifferences  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 108).take 3 = ["סמיכה", "ושחיטת", "צפון"]) ∧
    (mealRules true true = (false,false) ∧ mealRules false true = (false,true) ∧ mealRules true false = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReadinessAndAltarLocation
