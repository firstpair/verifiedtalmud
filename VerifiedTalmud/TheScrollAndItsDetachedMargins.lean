import VerifiedTalmud.Catalog
/-! 116a:6. The observation about hand impurity is consistent with inherent sanctity or with sanctity derived from attachment to the scroll. The proposed answer allows attachment alone to account for the evidence. The models disagree precisely when the margin stands alone. -/
namespace Talmud.TheScrollAndItsDetachedMargins
open Catalog

def words : List String := ["ת\"ש", "הגליונין", "של", "מעלה", "ושל", "מטה", "שבין", "פרשה", "לפרשה", "שבין", "דף", "לדף", "שבתחלת", "הספר", "שבסוף", "הספר", "מטמאין", "את", "הידים", "דילמא", "אגב", "ס\"ת", "שאני"]

abbrev sacred256 (intrinsic attached : Bool) := intrinsic || attached

theorem textualCase (i : Bool) :
    ((words.drop 12).take 7 = ["שבתחלת", "הספר", "שבסוף", "הספר", "מטמאין", "את", "הידים"]) ∧
    (sacred256 i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a : Bool) :
    ((words.drop 19).take 4 = ["דילמא", "אגב", "ס\"ת", "שאני"]) ∧
    (sacred256 true a ≠ sacred256 false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheScrollAndItsDetachedMargins
