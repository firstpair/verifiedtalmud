import VerifiedTalmud.Catalog
/-! 68b:10. The flag says whether she examined only on the first day. The Gemara asks. -/
namespace Talmud.FirstDayExaminationOnly
open Catalog

def words : List String := ["בראשון", "מי", "איכא", "למאן", "דאמר"]

abbrev sufficient3103 (firstDayOnly : Bool) : Bool := !firstDayOnly

theorem textualCase  :
    ((words.drop 0).take 1 = ["בראשון"]) ∧
    (sufficient3103 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["מי", "איכא", "למאן", "דאמר"]) ∧
    (sufficient3103 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstDayExaminationOnly
