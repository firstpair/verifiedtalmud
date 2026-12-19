import VerifiedTalmud.Catalog
/-! 22b:19. Proposed. Suggested. -/
namespace Talmud.IsThisTheirDispute
open Catalog

def words : List String := ["לימא", "בהא", "קמיפלגי"]

abbrev proposed3635 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["לימא"]) ∧
    (proposed3635 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["בהא", "קמיפלגי"]) ∧
    (proposed3635 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IsThisTheirDispute
