import VerifiedTalmud.Catalog
/-! 38b:15. The objection distinguishes what was heard from Rabbi Nehemya about an outside offering from what was heard about laundering. The flags represent reports. Given a report on laundering, compare the record with the earlier state in which only the outside ruling could be documented. -/
namespace Talmud.SeparateEvidenceForLaundering
open Catalog

def words : List String := ["אימר", "דשמעת", "ליה", "לר'", "נחמיה", "לענין", "העלאה", "מידי", "דהוי", "אאיברים", "ופדרים", "לענין", "כיבוס", "מי", "שמעת", "ליה", "אין"]

abbrev evidence2105 (outside laundry : Bool) := outside && laundry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 3).take 2 = ["לר'", "נחמיה"]) else
  false

theorem textualCase (o l : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 0).take 7 = ["אימר", "דשמעת", "ליה", "לר'", "נחמיה", "לענין", "העלאה"] ∧
     (words.drop 11).take 5 = ["לענין", "כיבוס", "מי", "שמעת", "ליה"]) ∧
    (evidence2105 o l ≠ o ↔ o = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases l <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 11).take 6 = ["לענין", "כיבוס", "מי", "שמעת", "ליה", "אין"]) ∧
    (evidence2105 o true ≠ evidence2105 o false ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SeparateEvidenceForLaundering
