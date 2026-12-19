import VerifiedTalmud.Catalog
/-! 26b:21. Yes. There is. -/
namespace Talmud.InAllOfThem
open Catalog

def words : List String := ["ובכולן", "יש", "בהן"]

abbrev all4101 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ובכולן"]) ∧
    (all4101 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["יש", "בהן"]) ∧
    (all4101 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InAllOfThem
