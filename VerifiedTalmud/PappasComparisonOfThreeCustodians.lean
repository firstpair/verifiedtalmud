import VerifiedTalmud.Catalog
/-! 34a:8–10. The baraita supporting Yohanan records an undertaking to pay instead of taking the oath. Treat a usual defense as available here. Classify the borrower’s work-related loss defense as exceptional. Compare the stated admissions with a bare undertaking by the borrower. -/
namespace Talmud.PappasComparisonOfThreeCustodians
open Catalog

def paragraph8 : List String := ["תניא", "כותיה", "דר'", "יוחנן", "השוכר", "פרה", "מחבירו", "ונגנבה", "ואמר", "הלה", "הריני", "משלם", "ואיני", "נשבע", "ואח\"כ", "נמצא", "הגנב", "משלם", "תשלומי", "כפל", "לשוכר"]
def paragraph9 : List String := ["אמר", "רב", "פפא", "שומר", "חנם", "כיון", "שאמר", "פשעתי", "מקנה", "ליה", "כפילא", "דאי", "בעי", "פטר", "נפשיה", "בגניבה", "שומר", "שכר", "כיון", "שאמר", "נגנבה", "מקנה", "ליה", "כפילא", "דאי", "בעי", "פטר", "נפשיה", "בשבורה", "ומתה"]
def paragraph10 : List String := ["שואל", "שאומר", "הריני", "משלם", "לא", "מקני", "ליה", "כפילא", "במאי", "הוה", "ליה", "למפטר", "נפשיה", "במתה", "מחמת", "מלאכה", "מתה", "מחמת", "מלאכה", "לא", "שכיח"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev voices := [«rabbi-yochanan-b-napacha»,«rav-pappa»]
abbrev transfers (undertakes usualDefense : Bool) := undertakes && usualDefense

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["דר'", "יוחנן"]) else
  if p = «rav-pappa» then decide ((words.drop 22).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 4 = ["תניא", "כותיה", "דר'", "יוחנן"] ∧
     (words.drop 10).take 4 = ["הריני", "משלם", "ואיני", "נשבע"] ∧
     (words.drop 17).take 4 = ["משלם", "תשלומי", "כפל", "לשוכר"]) ∧
    (voices.Nodup ∧ transfers true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 21).take 8 = ["אמר", "רב", "פפא", "שומר", "חנם", "כיון", "שאמר", "פשעתי"] ∧
     (words.drop 37).take 5 = ["שומר", "שכר", "כיון", "שאמר", "נגנבה"] ∧
     (words.drop 67).take 5 = ["מתה", "מחמת", "מלאכה", "לא", "שכיח"]) ∧
    (transfers u true ≠ transfers u false ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.PappasComparisonOfThreeCustodians
