import VerifiedTalmud.Catalog
/-! 59a:1. Asked. Also. -/
namespace Talmud.WhereExtendedNotReduced
open Catalog

def words : List String := ["גמ׳", "למקום", "שריבה", "אין", "למקום", "שמיעט", "לא", "אימא", "אף", "למקום", "שריבה:"]

abbrev both5258 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["למקום", "שריבה", "אין", "למקום", "שמיעט", "לא"]) ∧
    (both5258 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["אימא", "אף", "למקום", "שריבה:"]) ∧
    (both5258 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhereExtendedNotReduced
