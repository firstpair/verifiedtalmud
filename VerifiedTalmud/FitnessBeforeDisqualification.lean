import VerifiedTalmud.Catalog
/-! 102a:1–2, 102a:3–4, 102a:6, 102a:10–11, 102a:12–13. On the opening answer, count an intervening opportunity before sprinkling but none before slaughter, for meat without earlier fitness. Its earlier fitness is sufficient even when the intent arises as early as removal of the handful, analogous to slaughter. Rav Ashi initially distinguishes the two possible acts. Only potential redemption is treated here as realized. Under Rabbi Yehoshua’s rule the issue is prior permission to priests. Readiness to become disqualified after permission differs from actual delay before permission. Take an offering previously permitted but now disqualified. The objection contrasts liability keyed to present permission with Rabbi Yehoshua’s wording. Rav Ashi then separates misuse and impurity. -/
namespace Talmud.FitnessBeforeDisqualification
open Catalog

def paragraph1 : List String := ["ואי", "בעי", "זריק", "וקתני", "דאינו", "מטמא", "טומאת", "אוכלין", "מאי", "לאו", "דפיגל", "בזריקה", "לא", "דפיגל", "בשחיטה"]
def paragraph2 : List String := ["אבל", "פיגל", "בזריקה", "מאי", "הכי", "נמי", "דמטמא", "טומאת", "אוכלין"]
def paragraph3 : List String := ["אדתני", "פיגל", "במנחה", "מטמא", "טומאת", "אוכלין", "ליפלוג", "בדידה", "במה", "דברים", "אמורים", "דפיגל", "בשחיטה", "אבל", "פיגל", "בזריקה", "מטמא", "טומאת", "אוכלין"]
def paragraph4 : List String := ["פיגל", "במנחה", "איצטריכא", "ליה", "דאף", "על", "גב", "דפיגל", "בקמיצה", "דקומץ", "במנחה", "כשחיטה", "דמי", "אפילו", "הכי", "מטמא", "טומאת", "אוכלין", "הואיל", "והיתה", "לו", "שעת", "הכושר", "מעיקרו"]
def paragraph6 : List String := ["דאי", "בעי", "פריק", "אמר", "אי", "בעי", "הוה", "זריק", "לא", "אמרינן"]
def paragraph10 : List String := ["קתני", "מיהא", "רישא", "שלנה", "ושנטמאת", "ושיצאה", "מאי", "לאו", "לנה", "ממש", "והכא", "דאי", "בעי", "הוה", "זריק", "הוא", "וקתני", "דאין", "מועלין"]
def paragraph11 : List String := ["לא", "ראויה", "לצאת", "וראויה", "לטמא", "וראויה", "ללין"]
def paragraph12 : List String := ["אבל", "לינה", "ממש", "מאי", "הכי", "נמי", "דמועלין", "האי", "כל", "שהיה", "לו", "שעת", "היתר", "לכהנים", "וכל", "שלא", "היתה", "לו", "שעת", "היתר", "לכהנים"]
def paragraph13 : List String := ["כל", "שיש", "לו", "שעת", "היתר", "לכהנים", "אין", "מועלין", "בה", "וכל", "שאין", "לה", "שעת", "היתר", "לכהנים", "מועלין", "בה", "מיבעי", "ליה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph6 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
def context101bp24 : List String := ["והא", "פיגל", "בין", "בקדשי", "קדשים", "בין", "בקדשים", "קלים", "מצוה", "למיזרקיה"]
def context102ap5 : List String := ["אמר", "רב", "אשי", "אמריתה", "לשמעתא", "קמיה", "דרב", "נחמן", "אפילו", "תימא", "לן", "ממש", "ואפילו", "תימא", "דפיגל", "בזריקה"]
def context102ap7 : List String := ["מיתיבי", "כלל", "אמר", "רבי", "יהושע", "כל", "שהיתה", "לו", "שעת", "היתר", "לכהנים", "אין", "מועלין", "בה", "וכל", "שלא", "היתה", "לו", "שעת", "היתר", "לכהנים", "מועלין", "בה"]
def context102ap14 : List String := ["אלא", "אמר", "רב", "אשי", "מעילה", "אטומאה", "קא", "רמית"]
def hadFitness (earlier delayed : Bool) := earlier || delayed
def potentialAct (redeem possible : Bool) := redeem && possible
def misuse (everPermitted : Bool) := !everPermitted
def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context102ap5.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context102ap7.drop 1).take 4 = ["כלל", "אמר", "רבי", "יהושע"]) else
  false

theorem stageOfIntent  :
    ((words.drop 12).take 3 = ["לא", "דפיגל", "בשחיטה"] ∧
     (words.drop 15).take 4 = ["אבל", "פיגל", "בזריקה", "מאי"]) ∧
    (((context101bp24.drop 8).take 2 = ["מצוה", "למיזרקיה"]) ∧ (hadFitness false false = false ∧ hadFitness false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem mealOffering (later : Bool) :
    ((words.drop 30).take 2 = ["ליפלוג", "בדידה"] ∧
     (words.drop 61).take 6 = ["הואיל", "והיתה", "לו", "שעת", "הכושר", "מעיקרו"]) ∧
    (hadFitness true later = true) := by
  refine ⟨by decide, ?_⟩
  cases later <;> decide

theorem redeemOrSprinkle  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 67).take 4 = ["דאי", "בעי", "פריק", "אמר"]) ∧
    (potentialAct true true ≠ potentialAct false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem overnight  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 80).take 3 = ["שלנה", "ושנטמאת", "ושיצאה"] ∧
     (words.drop 97).take 6 = ["ראויה", "לצאת", "וראויה", "לטמא", "וראויה", "ללין"]) ∧
    (misuse true = false ∧ misuse false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem pastOrPresent  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 111).take 6 = ["כל", "שהיה", "לו", "שעת", "היתר", "לכהנים"] ∧
     (words.drop 124).take 6 = ["כל", "שיש", "לו", "שעת", "היתר", "לכהנים"]) ∧
    (((context102ap14.drop 4).take 4 = ["מעילה", "אטומאה", "קא", "רמית"]) ∧ (misuse true ≠ misuse false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FitnessBeforeDisqualification
