import VerifiedTalmud.Catalog
/-! 23b:1. Unknown killer. Increase weeping. -/
namespace Talmud.IncreaseWeepingForCalf
open Catalog

def words : List String := ["אינה", "מביאה", "עגלה", "ערופה", "ועוד", "(דברים", "כא,", "א)", "לא", "נודע", "מי", "הכהו", "כתיב", "והא", "נודע", "מי", "הכהו", "אלא", "כדי", "להרבות", "בבכיה"]

abbrev weeping4754 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 5 = ["לא", "נודע", "מי", "הכהו", "כתיב"]) ∧
    (weeping4754 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 4 = ["אלא", "כדי", "להרבות", "בבכיה"]) ∧
    (weeping4754 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncreaseWeepingForCalf
