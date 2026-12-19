import VerifiedTalmud.Catalog
/-! 3a:10. The flag says whether one of three. Not. -/
namespace Talmud.OneOfThreeShears
open Catalog

def words : List String := ["השתא", "נמי", "אתי", "למגזייה", "חדא", "מתלת", "גאיז", "חדא", "מתרתי", "לא", "גאיז"]

abbrev shears5607 (ofThree : Bool) : Bool := ofThree

theorem textualCase  :
    ((words.drop 4).take 3 = ["חדא", "מתלת", "גאיז"]) ∧
    (shears5607 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["חדא", "מתרתי", "לא", "גאיז"]) ∧
    (shears5607 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneOfThreeShears
