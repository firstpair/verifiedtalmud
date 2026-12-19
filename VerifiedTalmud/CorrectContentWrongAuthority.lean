import VerifiedTalmud.Catalog
/-! 89a:9. The Mishnah’s case turns on the claimed source of the prophecy. Correct classification of purity is no defense. Hold the claimed authority fixed. This checks the stated warning, leaving aside other offenses. -/
namespace Talmud.CorrectContentWrongAuthority
open Catalog

def words : List String := ["המתנבא", "בשם", "עבודת", "כוכבים", "ואומר", "כך", "אמרה", "עבודת", "כוכבים", "אפי'", "כוון", "את", "ההלכה", "לטמא", "את", "הטמא", "ולטהר", "את", "הטהור"]

def fallsUnderWarning (speaksForIdol _accurate : Bool) := speaksForIdol

theorem textualCase  :
    ((words.drop 0).take 4 = ["המתנבא", "בשם", "עבודת", "כוכבים"]) ∧
    (fallsUnderWarning true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (idol correct : Bool) :
    ((words.drop 9).take 10 = ["אפי'", "כוון", "את", "ההלכה", "לטמא", "את", "הטמא", "ולטהר", "את", "הטהור"]) ∧
    (fallsUnderWarning idol correct = fallsUnderWarning idol (!correct)) := by
  refine ⟨by decide, ?_⟩
  cases idol <;> cases correct <;> decide

end Talmud.CorrectContentWrongAuthority
