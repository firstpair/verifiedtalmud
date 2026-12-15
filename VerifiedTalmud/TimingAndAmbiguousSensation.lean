import VerifiedTalmud.Catalog
/-! 57b:15. Model the initial objection by taking a definite sensation as sufficient evidence under the remaining assumptions. Keep sensation present in both cases. The suggested alternative explanation undercuts certainty in the delayed case only. -/
namespace Talmud.TimingAndAmbiguousSensation
open Catalog

def words : List String := ["היכי", "דמי", "אי", "דארגישה", "לאחר", "זמן", "אמאי", "פטורין", "מן", "הקרבן", "אלא", "לאו", "דלא", "ארגישה", "וקתני", "נמצא", "על", "שלה", "אתיום", "טמאין", "וחייבין", "בקרבן", "לא", "לעולם", "דארגישה", "ואימא", "הרגשת", "שמש", "הוה"]

abbrev certain (felt immediate alternative : Bool) := felt && (immediate || !alternative)

theorem textualCase (a : Bool) :
    ((words.drop 2).take 8 = ["אי", "דארגישה", "לאחר", "זמן", "אמאי", "פטורין", "מן", "הקרבן"]) ∧
    (certain true false a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 15).take 7 = ["נמצא", "על", "שלה", "אתיום", "טמאין", "וחייבין", "בקרבן"] ∧
     (words.drop 22).take 7 = ["לא", "לעולם", "דארגישה", "ואימא", "הרגשת", "שמש", "הוה"]) ∧
    (certain true true a ≠ certain true false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TimingAndAmbiguousSensation
