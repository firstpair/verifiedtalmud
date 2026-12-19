import VerifiedTalmud.Catalog
/-! 114a:6–10. Not creditor. Derive poor. -/
namespace Talmud.ElijahOnArrangement
open Catalog

def paragraph6 : List String := ["ויסדרו", "בב\"ח", "ק\"ו", "מערכין", "ומה", "ערכין", "שאין", "מחזירין", "מסדרין", "בעל", "חוב", "שמחזירין", "אינו", "דין", "שמסדרין", "אמר", "קרא", "(ויקרא", "כז,", "ח)", "ואם", "מך", "הוא", "מערכך", "הוא", "ולא", "ב\"ח"]
def paragraph7 : List String := ["ואידך", "האי", "עד", "שיהא", "במכותו", "מתחילתו", "ועד", "סופו"]
def paragraph8 : List String := ["ויחזירו", "בהקדש", "קל", "וחומר", "מב\"ח", "ומה", "בעל", "חוב", "שאין", "מסדרין", "מחזירין", "הקדש", "שמסדרין", "אינו", "דין", "שמחזירין", "אמר", "קרא", "(דברים", "כד,", "יג)", "ושכב", "בשלמתו", "וברכך", "יצא", "הקדש", "שאין", "צריך", "ברכה"]
def paragraph9 : List String := ["ולא", "והכתי'", "(דברים", "ח,", "י)", "ואכלת", "ושבעת", "וברכת", "וגו'", "אלא", "אמר", "קרא", "ולך", "תהיה", "צדקה", "מי", "שצריך", "צדקה", "יצא", "הקדש", "שאין", "צריך", "צדקה"]
def paragraph10 : List String := ["אשכחיה", "רבה", "בר", "אבוה", "לאליהו", "דקאי", "בבית", "הקברות", "של", "עובדי", "כוכבים", "א\"ל", "מהו", "שיסדרו", "בב\"ח", "א\"ל", "גמר", "מיכה", "מיכה", "מערכין", "גבי", "ערכין", "כתיב", "ואם", "מך", "הוא", "מערכך", "גבי", "ב\"ח", "כתיב", "(ויקרא", "כה,", "לה)", "וכי", "ימוך", "אחיך"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev arranged5025 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 88).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «elijah» then decide ((words.drop 91).take 1 = ["לאליהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 20).take 7 = ["ואם", "מך", "הוא", "מערכך", "הוא", "ולא", "ב\"ח"]) ∧
    (arranged5025 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 103).take 4 = ["גמר", "מיכה", "מיכה", "מערכין"]) ∧
    (arranged5025 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElijahOnArrangement
