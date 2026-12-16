import VerifiedTalmud.Catalog
/-! 30b:1. The earlier evening inspection is counted once. The mishna explicitly retains the later inspection despite the earlier one. Count each recorded event separately. -/
namespace Talmud.TheSecondExaminationByTorchlight
open Catalog

def words : List String := ["של", "זהב", "אע\"פ", "שהוא", "מבוקר", "מבערב", "מבקרין", "אותו", "לאור", "אבוקות"]

abbrev checks167 (evening torch : Bool) : Nat := (if evening then 1 else 0) + (if torch then 1 else 0)

theorem textualCase  :
    ((words.drop 2).take 4 = ["אע\"פ", "שהוא", "מבוקר", "מבערב"]) ∧
    (checks167 true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 6).take 4 = ["מבקרין", "אותו", "לאור", "אבוקות"]) ∧
    (checks167 e true = checks167 e false + 1) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheSecondExaminationByTorchlight
