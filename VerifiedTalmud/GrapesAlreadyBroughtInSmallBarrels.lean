import VerifiedTalmud.Catalog
/-! 59b:1. The completed case concerns use of the grapes already transported in small barrels. The reply separates prior authorization from the status of the delivered grapes. -/
namespace Talmud.GrapesAlreadyBroughtInSmallBarrels
open Catalog

def words : List String := ["ובדודורין", "אע\"פ", "שהיין", "מזלף", "עליהן", "מותר", "א\"ל", "הביא", "קאמרת", "אנא", "לכתחלה", "קאמינא"]

inductive Stage where | advance | completed deriving DecidableEq
abbrev allow (s : Stage) := s == Stage.completed

theorem textualCase  :
    ((words.drop 0).take 6 = ["ובדודורין", "אע\"פ", "שהיין", "מזלף", "עליהן", "מותר"]) ∧
    (allow .completed = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Stage) :
    ((words.drop 7).take 5 = ["הביא", "קאמרת", "אנא", "לכתחלה", "קאמינא"]) ∧
    (allow s = true ↔ s = Stage.completed) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GrapesAlreadyBroughtInSmallBarrels
