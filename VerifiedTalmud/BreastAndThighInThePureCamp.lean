import VerifiedTalmud.Catalog
/-! 55a:13–16. Camp 3 is that of the Divine Presence, 2 the Levites’ and 1 the Israelites’. Each verse moves the portions out by one camp. Rava’s reading removes the portions from all three camps at once and brings them back into one, reaching the same camp. The objection is that removal too should go one camp at a time, and a verse bars eating outside altogether. -/
namespace Talmud.BreastAndThighInThePureCamp
open Catalog

def paragraph13 : List String := ["אמר", "אביי", "אמר", "קרא", "(ויקרא", "י,", "יג)", "ואכלתם", "אותה", "במקום", "קדוש", "אותה", "במקום", "קדוש", "ולא", "אחרת", "במקום", "קדוש", "אפקה", "למחנה", "לויה", "הדר", "כתיב", "במקום", "טהור", "אפקה", "למחנה", "ישראל"]
def paragraph14 : List String := ["רבא", "אמר", "אותה", "במקום", "קדוש", "ולא", "אחרת", "במקום", "קדוש", "אפקה", "לגמרי", "הדר", "כתב", "רחמנא", "תאכלו", "במקום", "טהור", "עיילא", "למחנה", "ישראל"]
def paragraph15 : List String := ["ואימא", "עיילא", "למחנה", "לויה", "לחדא", "מעיילינן", "לתרתי", "לא", "מעיילינן"]
def paragraph16 : List String := ["אי", "הכי", "אפוקי", "נמי", "לחדא", "מפקינן", "מתרתי", "לא", "מפקינן", "ועוד", "(דברים", "יב,", "יז)", "לא", "תוכל", "לאכול", "בשעריך", "כתיב", "אלא", "מחוורתא", "כדאביי:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev place (start out back : Nat) := start - out + back
abbrev stepwise (outAtOnce camps : Nat) : Bool := decide (outAtOnce ≤ 1) && decide (outAtOnce < camps)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 4 = ["אמר", "אביי", "אמר", "קרא"]) else
  if p = «rava» then decide ((words.drop 28).take 5 = ["רבא", "אמר", "אותה", "במקום", "קדוש"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 10 = ["אפקה", "למחנה", "לויה", "הדר", "כתיב", "במקום", "טהור", "אפקה", "למחנה", "ישראל"]) ∧
    (place 3 1 0 = 2 ∧ place 2 1 0 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 61).take 5 = ["לחדא", "מפקינן", "מתרתי", "לא", "מפקינן"] ∧
     (words.drop 75).take 2 = ["אלא", "מחוורתא"]) ∧
    (place 3 3 1 = 1 ∧ stepwise 3 3 = false ∧ stepwise 1 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreastAndThighInThePureCamp
