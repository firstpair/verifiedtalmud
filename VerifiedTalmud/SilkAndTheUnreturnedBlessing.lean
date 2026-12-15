import VerifiedTalmud.Catalog
/-! 27b:21–22. Compare the final word of the wish with the final word of the account of the covering. Record literal covering and whether a blessing was returned. Leave any effect of a reciprocal blessing unspecified. -/
namespace Talmud.SilkAndTheUnreturnedBlessing
open Catalog

def paragraph21 : List String := ["רב", "הונא", "הוה", "אסר", "ריתא", "וקאי", "קמיה", "דרב", "אמר", "ליה", "מאי", "האי", "א\"ל", "לא", "הוה", "לי", "קידושא", "ומשכנתיה", "להמיינאי", "ואתאי", "ביה", "קידושא", "א\"ל", "יהא", "רעוא", "דתיטום", "בשיראי"]
def paragraph22 : List String := ["כי", "איכלל", "רבה", "בריה", "רב", "הונא", "איניש", "גוצא", "הוה", "גנא", "אפוריא", "אתיין", "בנתיה", "וכלתיה", "שלחן", "ושדיין", "מנייהו", "עליה", "עד", "דאיטום", "בשיראי", "שמע", "רב", "ואיקפד", "אמר", "מאי", "טעמא", "לא", "אמרת", "לי", "כי", "ברכתיך", "וכן", "למר"]

def words : List String := paragraph21 ++ paragraph22
abbrev fulfilled (covered reciprocated : Bool) := (covered, reciprocated)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 7).take 1 = ["דרב"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 29).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 23).take 4 = ["יהא", "רעוא", "דתיטום", "בשיראי"] ∧
     (words.drop 27).take 4 = ["כי", "איכלל", "רבה", "בריה"] ∧
     (words.drop 45).take 3 = ["עד", "דאיטום", "בשיראי"]) ∧
    (paragraph21.getLast? = some "בשיראי" ∧ "בשיראי" ∈ paragraph22) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 48).take 13 = ["שמע", "רב", "ואיקפד", "אמר", "מאי", "טעמא", "לא", "אמרת", "לי", "כי", "ברכתיך", "וכן", "למר"]) ∧
    ((fulfilled c false).1 = (fulfilled c true).1 ∧ (fulfilled c false).2 ≠ (fulfilled c true).2) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SilkAndTheUnreturnedBlessing
