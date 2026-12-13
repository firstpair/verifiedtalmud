import VerifiedTalmud.Catalog
/-! Yoma 22b:18–20. Two versions of Rav Nahman’s apology.
The next two reports share an intermediary but distinguish the question
about the dynasty from the question about punishment. -/
namespace Talmud.SaulAddress
open Catalog

def shortForm : List String := ["נעניתי", "לכם", "עצמות", "שאול", "בן", "קיש"]
def fullForm : List String := ["נעניתי", "לכם", "עצמות", "שאול", "בן", "קיש", "מלך", "ישראל"]
def citation : List String := ["נחש", "העמוני", "ויחן", "על", "יבש", "גלעד"]

def address (p : Person) (words : List String) := p = «king-saul» ∧ (words = shortForm ∨ words = fullForm)
theorem extension : fullForm = shortForm ++ ["מלך","ישראל"] := by decide
theorem sameName : shortForm.drop 3 = (fullForm.drop 3).take 3 ∧ shortForm ≠ fullForm := by decide
theorem longer (w : List String) (h : address «king-saul» w) :
    shortForm.length < w.length ↔ w = fullForm := by
  rcases h.2 with rfl|rfl <;> decide
def report (via speaker : Person) (dynasty : Bool) :=
  via = «rav-yehudah-b-yechezkel» ∧ ((speaker = «shmuel-(amora)» ∧ dynasty = true) ∨ (speaker = «rav» ∧ dynasty = false))
theorem different (p q : Person) (h : report «rav-yehudah-b-yechezkel» p true) (k : report «rav-yehudah-b-yechezkel» q false) :
    p = «shmuel-(amora)» ∧ q = «rav» ∧ p ≠ q := by
  have : «shmuel-(amora)» ≠ «rav» := by decide
  unfold report at *
  grind
theorem lastWords : citation.take 2 = ["נחש","העמוני"] ∧ citation.drop 4 = ["יבש","גלעד"] := by decide

end Talmud.SaulAddress
