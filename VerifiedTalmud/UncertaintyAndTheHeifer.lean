import VerifiedTalmud.Catalog
/-! 47b:12. The baraita requires uncertainty about the killer. All other prerequisites are grouped separately. When the killer is known, even meeting the other requirements cannot supply the missing uncertainty. -/
namespace Talmud.UncertaintyAndTheHeifer
open Catalog

def words : List String := ["משרבו", "הרוצחין", "כו'", "ת\"ר", "משרבו", "הרוצחנין", "בטלה", "עגלה", "ערופה", "לפי", "שאינה", "באה", "אלא", "על", "הספק", "משרבו", "הרוצחנין", "בגלוי", "בטלה", "עגלה", "ערופה"]

def eligibleForRite (unknown otherConditions : Bool) : Bool := unknown && otherConditions

theorem textualCase  :
    ((words.drop 9).take 6 = ["לפי", "שאינה", "באה", "אלא", "על", "הספק"]) ∧
    (eligibleForRite true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (unknown otherConditions : Bool) :
    ((words.drop 15).take 6 = ["משרבו", "הרוצחנין", "בגלוי", "בטלה", "עגלה", "ערופה"]) ∧
    (eligibleForRite unknown otherConditions = true → unknown = true) := by
  refine ⟨by decide, ?_⟩
  cases unknown <;> cases otherConditions <;> decide

end Talmud.UncertaintyAndTheHeifer
