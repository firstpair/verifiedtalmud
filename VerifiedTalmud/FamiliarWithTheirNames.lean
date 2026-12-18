import VerifiedTalmud.Catalog
/-! 62a:1. The flag says whether he knows the non-kosher birds. Two signs. -/
namespace Talmud.FamiliarWithTheirNames
open Catalog

def words : List String := ["היה", "בקי", "בהן", "ובשמותיהן", "עוף", "הבא", "בסימן", "אחד", "טהור", "לא", "היה", "בקי", "בהן", "ובשמותיהן", "בסימן", "אחד", "טמא", "בשני", "סימנין", "טהור", "והוא", "שיכיר", "עורב"]

abbrev signsNeeded2665 (familiar : Bool) : Nat := if familiar then 1 else 2

theorem textualCase  :
    ((words.drop 0).take 9 = ["היה", "בקי", "בהן", "ובשמותיהן", "עוף", "הבא", "בסימן", "אחד", "טהור"]) ∧
    (signsNeeded2665 true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 11 = ["לא", "היה", "בקי", "בהן", "ובשמותיהן", "בסימן", "אחד", "טמא", "בשני", "סימנין", "טהור"]) ∧
    (signsNeeded2665 false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FamiliarWithTheirNames
