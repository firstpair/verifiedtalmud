import VerifiedTalmud.Catalog
/-! 16b:4. Hold the testimony fixed. In the stated case the disputed exclusion turns on concern about confusion with ordinary document authentication by one witness. Compare imposing and withholding this decree. Joint production removes the particular objection, without deciding unrelated conditions of validity. -/
namespace Talmud.TheDecreeAboutOneWitnessRatification
open Catalog

def words : List String := ["וכי", "אין", "גט", "יוצא", "מתחת", "ידי", "שניהם", "במאי", "פליגי", "מר", "סבר", "גזרינן", "דלמא", "אתיא", "לאיחלופי", "בקיום", "שטרות", "דעלמא", "בעד", "אחד", "ומר", "סבר", "לא", "גזרינן"]

abbrev excluded169 (joint decree : Bool) := !joint && decree

theorem textualCase (d : Bool) :
    ((words.drop 0).take 7 = ["וכי", "אין", "גט", "יוצא", "מתחת", "ידי", "שניהם"] ∧
     (words.drop 11).take 9 = ["גזרינן", "דלמא", "אתיא", "לאיחלופי", "בקיום", "שטרות", "דעלמא", "בעד", "אחד"]) ∧
    (excluded169 false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (j : Bool) :
    ((words.drop 9).take 3 = ["מר", "סבר", "גזרינן"] ∧
     (words.drop 20).take 4 = ["ומר", "סבר", "לא", "גזרינן"]) ∧
    (excluded169 j true ≠ excluded169 j false ↔ j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.TheDecreeAboutOneWitnessRatification
