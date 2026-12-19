import VerifiedTalmud.Catalog
/-! 22b:7. A full day. Unresolved. -/
namespace Talmud.BloodSoftNotHardened
open Catalog

def words : List String := ["שרץ", "ונבלה", "דאקושי", "בעינן", "מעת", "לעת", "אבל", "דם", "דרכיך", "לא", "או", "דלמא", "לא", "שנא", "תיקו"]

abbrev resolved3803 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["שרץ", "ונבלה", "דאקושי", "בעינן", "מעת", "לעת"]) ∧
    (resolved3803 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 9 = ["אבל", "דם", "דרכיך", "לא", "או", "דלמא", "לא", "שנא", "תיקו"]) ∧
    (resolved3803 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodSoftNotHardened
