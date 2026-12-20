import VerifiedTalmud.Catalog
/-! 16b:1, 16b:4, 16b:15, 16b:30. Represent the two alternatives signaled by the repeated wording as varying one stage while holding two fixed. An explanation requiring all three cannot be indifferent to that change. Record the difficulty without resolving it. For Rabbi Meir’s condition of completing the permitting rites, Rabba supplies new animals. Rava counts further applications for piggul even in the one-pair case. Without either premise, the objection treats what remains as water. In explaining Rabbi Yoḥanan, Rava treats sanctifying the bread as an enabling act. If oven baking had completed that sanctification, this particular reason for including slaughter would disappear. The Pumbedita teachers consider intent while burning one component. Targeting the other burning involves both parts of the permitting act, unlike a thought confined to the remainder. -/
namespace Talmud.PartialServiceAndTheRemainingActs
open Catalog

def paragraph1 : List String := ["והא", "בין", "בין", "קתני", "קשיא:"]
def paragraph4 : List String := ["והאי", "כיון", "דחשיב", "בה", "בפנים", "פסליה", "כי", "מדי", "בהיכל", "מיא", "בעלמא", "הוא", "דקא", "מדי"]
def paragraph15 : List String := ["א\"ל", "מי", "סברת", "לחם", "בתנור", "קדוש", "שחיטת", "כבשים", "מקדשא", "ליה", "והבא", "לקדש", "כבא", "להתיר", "דמי"]
def paragraph30 : List String := ["אמרי"]
def context16ap17 : List String := ["מתקיף", "לה", "רב", "אשי", "מידי", "שתק", "קתני", "אלא", "אמר", "רב", "אשי", "הכא", "במאי", "עסקי'", "כגון", "שפיגל", "בראשונה", "ובשניה", "ובשלישית", "דאמרי'", "אי", "ס\"ד", "כל", "העושה", "על", "דעת", "ראשונה", "הוא", "עושה", "מיהדר", "פגולי", "בשניה", "(ובשלישית)", "למה", "לי"]
def context16bp2 : List String := ["אמר", "מר", "ר\"מ", "אומר", "פגול", "וחייבין", "עליו", "כרת", "מכדי", "כרת", "לא", "מיחייב", "עד", "שיקרבו", "כל", "המתירין"]
def context16bp5 : List String := ["אמר", "רבה", "משכחת", "לה", "בארבעה", "פרים", "וארבעה", "שעירים"]
def context16bp6 : List String := ["רבא", "אמר", "אפילו", "תימא", "פר", "אחד", "ושעיר", "אחד", "לפגולי", "מרצי"]
def context16bp12 : List String := ["אמר", "רבא", "קסבר", "רבי", "יוחנן", "כל", "עבודה", "שאינה", "מתרת", "עבודה", "חשובה", "היא", "לפגל", "עליה", "בפני", "עצמה"]
def context16bp13 : List String := ["א\"ל", "אביי", "הרי", "שחיטת", "אחד", "מן", "הכבשים", "דעבודה", "שאינה", "מתירתה", "ופליגי"]
def context17ap1 : List String := ["חריפי", "דפומבדיתא", "הקטרה", "מפגלת", "הקטרה", "ואפילו", "לרבנן", "דאמרי", "אין", "מפגלין", "בחצי", "מתיר", "ה\"מ", "היכא", "דחישב", "ביה", "בשירים", "ולבונה", "במילתא", "קיימא", "אבל", "הכא", "דחישב", "לה", "בלבונה", "כמה", "דחישב", "ביה", "בכוליה", "מתיר", "דמי"]
def words : List String := paragraph1 ++ paragraph4 ++ paragraph15 ++ paragraph30

def repeated (first second third : Bool) := first && second && third
def counted (fresh special : Bool) := fresh || special
def enabling (permits sanctifies : Bool) := permits || sanctifies
def coversAll (first otherTarget : Bool) := first && otherTarget

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context16ap17.drop 0).take 4 = ["מתקיף", "לה", "רב", "אשי"]) else
  if p = «rabbi-meir» then decide ((context16bp2.drop 2).take 2 = ["ר\"מ", "אומר"]) else
  if p = «rabbah-b-nachmani» then decide ((context16bp5.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rava» then decide ((context16bp6.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context16bp12.drop 2).take 3 = ["קסבר", "רבי", "יוחנן"]) else
  if p = «abaye» then decide ((context16bp13.drop 1).take 3 = ["אביי", "הרי", "שחיטת"]) else
  false

theorem unanswered (b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context16ap17.drop 15).take 4 = ["שפיגל", "בראשונה", "ובשניה", "ובשלישית"] ∧
     (words.drop 0).take 5 = ["והא", "בין", "בין", "קתני", "קשיא:"]) ∧
    (repeated true b true ≠ repeated true (!b) true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem water (f s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (context16bp2.drop 12).take 4 = ["עד", "שיקרבו", "כל", "המתירין"] ∧
     (context16bp5.drop 4).take 4 = ["בארבעה", "פרים", "וארבעה", "שעירים"] ∧
     (context16bp6.drop 8).take 2 = ["לפגולי", "מרצי"] ∧
     (words.drop 6).take 5 = ["כיון", "דחשיב", "בה", "בפנים", "פסליה"] ∧
     (words.drop 14).take 5 = ["מיא", "בעלמא", "הוא", "דקא", "מדי"]) ∧
    (counted f s = false ↔ f = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem bread (p oven : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 5 = ["מי", "סברת", "לחם", "בתנור", "קדוש"] ∧
     (words.drop 25).take 9 = ["שחיטת", "כבשים", "מקדשא", "ליה", "והבא", "לקדש", "כבא", "להתיר", "דמי"]) ∧
    (enabling p (!oven) ≠ p ↔ p = false ∧ oven = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases oven <;> decide

theorem pumbedita (f : Bool) :
    ((context17ap1.drop 0).take 5 = ["חריפי", "דפומבדיתא", "הקטרה", "מפגלת", "הקטרה"] ∧
     (context17ap1.drop 25).take 6 = ["כמה", "דחישב", "ביה", "בכוליה", "מתיר", "דמי"] ∧
     (words.drop 34).take 1 = ["אמרי"]) ∧
    (coversAll f true ≠ coversAll f false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PartialServiceAndTheRemainingActs
