import VerifiedTalmud.Catalog
/-! 7a:1. Corner, first fruits, appearance. Kindness and Torah study. -/
namespace Talmud.NoFixedMeasure
open Catalog

def words : List String := ["הפאה", "והבכורים", "והראיון", "וגמילות", "חסדים", "ותלמוד", "תורה"]

abbrev measure4104 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["הפאה", "והבכורים", "והראיון"]) ∧
    (measure4104 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["וגמילות", "חסדים", "ותלמוד", "תורה"]) ∧
    (measure4104 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoFixedMeasure
