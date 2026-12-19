import VerifiedTalmud.Catalog
/-! 98b:6. Permitted from forbidden. Asks if all other prohibitions are excluded. -/
namespace Talmud.NaziriteRamNullification
open Catalog

def words : List String := ["ומי", "ילפינן", "מינה", "והתניא", "זהו", "היתר", "הבא", "מכלל", "איסור", "זהו", "למעוטי", "מאי", "לאו", "למעוטי", "כל", "איסורין", "שבתורה"]

abbrev excludesOthers4439 (onlyRam : Bool) : Bool := onlyRam

theorem textualCase  :
    ((words.drop 4).take 5 = ["זהו", "היתר", "הבא", "מכלל", "איסור"]) ∧
    (excludesOthers4439 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["לאו", "למעוטי", "כל", "איסורין", "שבתורה"]) ∧
    (excludesOthers4439 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziriteRamNullification
