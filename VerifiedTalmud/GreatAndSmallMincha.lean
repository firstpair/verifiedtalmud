import VerifiedTalmud.Catalog
/-! 26b:12. Six and a half. Nine and a half. -/
namespace Talmud.GreatAndSmallMincha
open Catalog

def words : List String := ["ואיזו", "היא", "מנחה", "גדולה", "משש", "שעות", "ומחצה", "ולמעלה", "ואיזו", "היא", "מנחה", "קטנה", "מתשע", "שעות", "ומחצה", "ולמעלה"]

abbrev greatHalfHours5146 : Nat := 13

theorem textualCase  :
    ((words.drop 0).take 8 = ["ואיזו", "היא", "מנחה", "גדולה", "משש", "שעות", "ומחצה", "ולמעלה"]) ∧
    (greatHalfHours5146 = 13) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 8 = ["ואיזו", "היא", "מנחה", "קטנה", "מתשע", "שעות", "ומחצה", "ולמעלה"]) ∧
    (greatHalfHours5146 = 13) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GreatAndSmallMincha
