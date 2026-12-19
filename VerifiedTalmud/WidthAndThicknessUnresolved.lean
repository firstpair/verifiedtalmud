import VerifiedTalmud.Catalog
/-! 19b:1. Asked. Unresolved. -/
namespace Talmud.WidthAndThicknessUnresolved
open Catalog

def words : List String := ["רוחבו", "מהו", "ישיבתו", "מהו", "עוביו", "מהו", "היקיפו", "מהו", "תיקו:"]

abbrev resolved4378 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["רוחבו", "מהו", "ישיבתו", "מהו"]) ∧
    (resolved4378 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["היקיפו", "מהו", "תיקו:"]) ∧
    (resolved4378 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WidthAndThicknessUnresolved
