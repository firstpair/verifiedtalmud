import VerifiedTalmud.Catalog
/-! 53a:25. Sneeze denotes the occasion for a greeting in the aligned account. Track application of the reported practice only. The concern is interruption of study. No affirmative practice outside the hall is inferred. -/
namespace Talmud.TheStudyHallAndTheCourtesyAfterASneeze
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "של", "בית", "רבן", "גמליאל", "לא", "היו", "אומרים", "מרפא", "בבית", "המדרש", "מפני", "בטול", "בית", "המדרש:"]

abbrev omittedByRule (hall sneeze : Bool) := hall && sneeze

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 5).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 7).take 6 = ["לא", "היו", "אומרים", "מרפא", "בבית", "המדרש"]) ∧
    (omittedByRule true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h s : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 13).take 4 = ["מפני", "בטול", "בית", "המדרש:"]) ∧
    ((s ≠ omittedByRule h s) ↔ h = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.TheStudyHallAndTheCourtesyAfterASneeze
