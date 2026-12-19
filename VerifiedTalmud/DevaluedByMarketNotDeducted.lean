import VerifiedTalmud.Catalog
/-! 98a:1. Cheaper. No. -/
namespace Talmud.DevaluedByMarketNotDeducted
open Catalog

def words : List String := ["ואי", "מחמת", "תרעא", "זיל", "לא", "מנכינן", "ליה"]

abbrev deducted5343 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואי", "מחמת", "תרעא", "זיל"]) ∧
    (deducted5343 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["לא", "מנכינן", "ליה"]) ∧
    (deducted5343 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DevaluedByMarketNotDeducted
