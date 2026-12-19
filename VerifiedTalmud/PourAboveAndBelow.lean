import VerifiedTalmud.Catalog
/-! 57b:8. Pour. Pour all. -/
namespace Talmud.PourAboveAndBelow
open Catalog

def words : List String := ["דתניא", "למעלה", "הוא", "אומר", "(ויקרא", "ד,", "כה)", "ואת", "דמו", "ישפוך", "ולמטה", "הוא", "אומר", "(ויקרא", "ד,", "ל)", "ואת", "כל", "דמה", "ישפוך"]

abbrev pour5699 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 3 = ["ואת", "דמו", "ישפוך"]) ∧
    (pour5699 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 4 = ["ואת", "כל", "דמה", "ישפוך"]) ∧
    (pour5699 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PourAboveAndBelow
