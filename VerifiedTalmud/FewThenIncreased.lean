import VerifiedTalmud.Catalog
/-! 91b:1. The flag says whether valued at the father’s death. Heirs acquired. -/
namespace Talmud.FewThenIncreased
open Catalog

def words : List String := ["זכו", "בהן", "יורשין", "כך", "מועטין", "ונתרבו", "זכו", "בהן", "יורשין"]

abbrev heirsAcquired3287 (atDeath : Bool) : Bool := atDeath

theorem textualCase  :
    ((words.drop 0).take 3 = ["זכו", "בהן", "יורשין"]) ∧
    (heirsAcquired3287 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 6 = ["כך", "מועטין", "ונתרבו", "זכו", "בהן", "יורשין"]) ∧
    (heirsAcquired3287 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FewThenIncreased
