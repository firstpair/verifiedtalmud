import VerifiedTalmud.Catalog
/-! 36a:7–8. MustTell marks a case requiring disclosure of the status. The second input is an independent credibility argument. Test the passage’s counterfactual as an alternative to silence without assuming the priest actually caused a blemish. -/
namespace Talmud.TwoGroundsForCreditingThePriest
open Catalog

def paragraph7 : List String := ["מהו", "דתימא", "התם", "הוא", "דאי", "בעיא", "לא", "אמרה", "אבל", "הכא", "דלא", "סגיא", "דלא", "אמרה", "דקדשים", "בחוץ", "לא", "אכיל"]
def paragraph8 : List String := ["אימא", "לא", "הפה", "שאסר", "הוא", "קמ\"ל", "דאי", "משום", "הכי", "הוה", "שדי", "ביה", "מומא", "דניכר", "ואכיל", "ליה"]

def words : List String := paragraph7 ++ paragraph8
abbrev silence (mustTell : Bool) := !mustTell
abbrev response (mustTell alternative : Bool) := silence mustTell || alternative

theorem textualCase (m : Bool) :
    ((words.drop 2).take 6 = ["התם", "הוא", "דאי", "בעיא", "לא", "אמרה"] ∧
     (words.drop 8).take 6 = ["אבל", "הכא", "דלא", "סגיא", "דלא", "אמרה"]) ∧
    (response m false = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 18).take 6 = ["אימא", "לא", "הפה", "שאסר", "הוא", "קמ\"ל"] ∧
     (words.drop 24).take 10 = ["דאי", "משום", "הכי", "הוה", "שדי", "ביה", "מומא", "דניכר", "ואכיל", "ליה"]) ∧
    (response m true ≠ silence m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoGroundsForCreditingThePriest
