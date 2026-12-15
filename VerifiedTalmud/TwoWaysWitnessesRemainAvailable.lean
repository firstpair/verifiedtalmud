import VerifiedTalmud.Catalog
/-! 4b:10–13. For travel between regions within Israel, isolate witness availability as the issue. Pilgrims supply the route to witnesses in the first explanation. After the Temple period the reply invokes fixed courts. Each flag records whether its stated mechanism supplies witnesses. -/
namespace Talmud.TwoWaysWitnessesRemainAvailable
open Catalog

def paragraph10 : List String := ["לרבה", "ניחא", "לרבא", "קשיא", "לא", "תימא", "ממדינה", "למדינה", "בארץ", "ישראל", "לא", "צריך", "אלא", "אימא", "הא", "באותה", "מדינה", "במדינת", "הים", "לא", "צריך"]
def paragraph11 : List String := ["אבל", "ממדינה", "למדינה", "בארץ", "ישראל", "מאי", "צריך", "ליתני", "המביא", "ממדינה", "למדינה", "סתם"]
def paragraph12 : List String := ["לעולם", "ממדינה", "למדינה", "בארץ", "ישראל", "נמי", "לא", "צריך", "דכיון", "דאיכא", "עולי", "רגלים", "מישכח", "שכיחי"]
def paragraph13 : List String := ["תינח", "בזמן", "שבית", "המקדש", "קיים", "בזמן", "שאין", "בית", "המקדש", "קיים", "מאי", "איכא", "למימר", "כיון", "דאיכא", "בתי", "דינין", "דקביעי", "מישכח", "שכיחי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev available (temple pilgrims courts : Bool) := if temple then pilgrims else courts
abbrev needDeclaration (temple pilgrims courts : Bool) := !available temple pilgrims courts

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["לרבה"]) else
  if p = «rava» then decide ((words.drop 2).take 1 = ["לרבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["לרבה", "ניחא", "לרבא", "קשיא"] ∧
     (words.drop 33).take 8 = ["לעולם", "ממדינה", "למדינה", "בארץ", "ישראל", "נמי", "לא", "צריך"] ∧
     (words.drop 41).take 6 = ["דכיון", "דאיכא", "עולי", "רגלים", "מישכח", "שכיחי"]) ∧
    (needDeclaration true true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 52).take 8 = ["בזמן", "שאין", "בית", "המקדש", "קיים", "מאי", "איכא", "למימר"] ∧
     (words.drop 60).take 7 = ["כיון", "דאיכא", "בתי", "דינין", "דקביעי", "מישכח", "שכיחי"]) ∧
    (needDeclaration true p c ≠ needDeclaration false p c ↔ p ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.TwoWaysWitnessesRemainAvailable
