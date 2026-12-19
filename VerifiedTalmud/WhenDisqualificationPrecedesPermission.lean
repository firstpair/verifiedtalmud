import VerifiedTalmud.Catalog
/-! 2a:1–2, 2a:4–5, 2a:6–8, 2a:9–10, 2a:11–12, 2a:13–14. Use Rabbi Yehoshua’s time-of-permission principle for the listed cases. A defect in either required step prevents the initial permission to priests. Overnight delay, impurity or removal after permission leave a past interval of fitness. Disqualified recipients in the contrasting example prevent that interval. Ulla reports Rabbi Yoḥanan’s teaching concerning death. The south is still a suitable place for lesser offerings, so the proposed analogy fails on ritual usefulness. Use true for north and false for south. The order is slaughter followed by receipt. Both mixed cases retain liability even though only one has northern receipt. Now use true for daytime and compare slaughter and sprinkling. Each order tests a different possible exception to misuse. Even where the service can establish disqualification through intent, that effect alone grants no interval of permitted eating. This does not equate every improper intent with piggul. -/
namespace Talmud.WhenDisqualificationPrecedesPermission
open Catalog

def paragraph1 : List String := ["מתני׳", "קדשים", "ששחטן", "בדרום", "מועלין", "בהן", "שחטן", "בדרום", "וקיבל", "דמן", "בצפון", "בצפון", "וקיבל", "דמן", "בדרום"]
def paragraph2 : List String := ["שחט", "ביום", "וזרק", "בלילה", "בלילה", "וזרק", "ביום", "או", "ששחטן", "חוץ", "לזמנו", "וחוץ", "למקומו", "מועלין", "בהן"]
def paragraph4 : List String := ["איזו", "היא", "שהיה", "לה", "שעת", "היתר", "לכהנים", "שלנה", "ושנטמאה", "ושיצאה"]
def paragraph5 : List String := ["ואיזו", "היא", "שלא", "היה", "לה", "שעת", "היתר", "לכהנים", "שנשחטה", "חוץ", "לזמנה", "חוץ", "למקומה", "ושקיבלו", "פסולין", "וזרקו", "את", "דמה"]
def paragraph6 : List String := ["גמ׳", "קתני", "קדשי", "קדשים", "ששחטן", "בדרום", "מועלין", "בהן", "פשיטא", "משום", "דשחיטתן", "בדרום", "אפיקינון", "מידי", "מעילה"]
def paragraph7 : List String := ["איצטריך", "סד\"א", "הואיל", "ואמר", "עולא", "א\"ר", "יוחנן", "קדשים", "שמתו", "יצאו", "מידי", "מעילה", "דבר", "תורה", "ה\"נ", "קדשי", "קדשים", "לגבי", "דרום", "כמה", "דחנקינון", "דמי"]
def paragraph8 : List String := ["קמ\"ל", "קדשים", "שמתו", "לא", "חזו", "כלל", "אבל", "דרום", "נהי", "דאינו", "ראוי", "לקדשי", "קדשים", "אבל", "ראוי", "הוא", "לקדשים", "קלים"]
def paragraph9 : List String := ["ל\"ל", "למיתני", "כל", "הני"]
def paragraph10 : List String := ["צריכי", "אי", "תנא", "שחטן", "בדרום", "וקיבל", "דמן", "בצפון", "הכא", "דאית", "בהו", "מעילה", "משום", "דקבלה", "בצפון", "הוא", "אבל", "שחטן", "בצפון", "וקיבל", "דמן", "בדרום", "הואיל", "וקיבל", "בדרום", "הוא", "נפיק", "מידי", "מעילה"]
def paragraph11 : List String := ["ואי", "תנא", "האי", "ה\"א", "יממא", "זמן", "הקרבה", "הוא", "אבל", "שחטה", "בלילה", "וזרק", "ביום", "לילה", "לאו", "זמן", "הקרבה", "והאי", "דשחט", "בלילה", "[אימא]", "דנפיק", "מידי", "מעילה"]
def paragraph12 : List String := ["ואי", "תנא", "שחטה", "בלילה", "ה\"א", "הואיל", "וקבל", "דמה", "ביום", "אית", "בה", "מעילה", "אבל", "שחטן", "ביום", "וזרק", "דמן", "בלילה", "הואיל", "ולאו", "זמן", "הקרבה", "הוא", "כמאן", "דחנקינון", "דמי", "ולא", "אית", "בהו", "מעילה", "קמשמע", "לן"]
def paragraph13 : List String := ["חוץ", "לזמנו", "וחוץ", "למקומו", "למאי", "חזו"]
def paragraph14 : List String := ["הואיל", "ומרצין", "לפיגולין"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
def context2ap3 : List String := ["כלל", "א\"ר", "יהושע", "כל", "שהיה", "לה", "שעת", "היתר", "לכהנים", "אין", "מועלין", "בה", "וכל", "שלא", "היה", "לה", "שעת", "היתר", "לכהנים", "מועלין", "בה"]
def context2ap7 : List String := ["איצטריך", "סד\"א", "הואיל", "ואמר", "עולא", "א\"ר", "יוחנן", "קדשים", "שמתו", "יצאו", "מידי", "מעילה", "דבר", "תורה", "ה\"נ", "קדשי", "קדשים", "לגבי", "דרום", "כמה", "דחנקינון", "דמי"]
def misuse (permittedEver : Bool) := !permittedEver
def validPair (first second : Bool) := first && second
def early (first second : Bool) := misuse (validPair first second)
def placeUseful (dead south : Bool) := !dead && south
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context2ap3.drop 2).take 7 = ["יהושע", "כל", "שהיה", "לה", "שעת", "היתר", "לכהנים"]) else
  if p = «ulla» then decide ((context2ap7.drop 3).take 2 = ["ואמר", "עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context2ap7.drop 6).take 3 = ["יוחנן", "קדשים", "שמתו"]) else
  false

theorem before (earlier later : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 1).take 3 = ["קדשים", "ששחטן", "בדרום"] ∧
     (words.drop 15).take 4 = ["שחט", "ביום", "וזרק", "בלילה"] ∧
     (words.drop 24).take 4 = ["חוץ", "לזמנו", "וחוץ", "למקומו"]) ∧
    (early false later = true ∧ early earlier false = true) := by
  refine ⟨by decide, ?_⟩
  cases earlier <;> cases later <;> decide

theorem after  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 37).take 3 = ["שלנה", "ושנטמאה", "ושיצאה"] ∧
     (words.drop 53).take 5 = ["ושקיבלו", "פסולין", "וזרקו", "את", "דמה"]) ∧
    (misuse true = false ∧ misuse false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem south  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 67).take 3 = ["משום", "דשחיטתן", "בדרום"] ∧
     (words.drop 80).take 7 = ["קדשים", "שמתו", "יצאו", "מידי", "מעילה", "דבר", "תורה"] ∧
     (words.drop 108).take 5 = ["אבל", "ראוי", "הוא", "לקדשים", "קלים"]) ∧
    (placeUseful true true = false ∧ placeUseful false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem locations  :
    ((words.drop 113).take 4 = ["ל\"ל", "למיתני", "כל", "הני"] ∧
     (words.drop 118).take 7 = ["אי", "תנא", "שחטן", "בדרום", "וקיבל", "דמן", "בצפון"] ∧
     (words.drop 134).take 5 = ["שחטן", "בצפון", "וקיבל", "דמן", "בדרום"]) ∧
    (early false true = true ∧ early true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem times  :
    ((words.drop 155).take 4 = ["שחטה", "בלילה", "וזרק", "ביום"] ∧
     (words.drop 183).take 5 = ["שחטן", "ביום", "וזרק", "דמן", "בלילה"]) ∧
    (early false true = early true false ∧ early true false ≠ early true true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem intent (effect : Bool) :
    ((words.drop 202).take 6 = ["חוץ", "לזמנו", "וחוץ", "למקומו", "למאי", "חזו"] ∧
     (words.drop 208).take 3 = ["הואיל", "ומרצין", "לפיגולין"]) ∧
    (misuse (effect && false) = true) := by
  refine ⟨by decide, ?_⟩
  cases effect <;> decide

end Talmud.WhenDisqualificationPrecedesPermission
