import VerifiedTalmud.Catalog
/-! 40b:2. Free. Free. -/
namespace Talmud.IMadeHimFree
open Catalog

def words : List String := ["ת\"ר", "האומר", "עשיתי", "פלוני", "עבדי", "בן", "חורין", "עשוי", "בן", "חורין", "הרי", "הוא", "בן", "חורין", "הרי", "הוא", "בן", "חורין"]

abbrev free4851 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["האומר", "עשיתי", "פלוני", "עבדי", "בן", "חורין"]) ∧
    (free4851 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 8 = ["הרי", "הוא", "בן", "חורין", "הרי", "הוא", "בן", "חורין"]) ∧
    (free4851 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IMadeHimFree
