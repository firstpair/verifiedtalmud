import VerifiedTalmud.Catalog
/-! 47a:10. Asked. Yes. -/
namespace Talmud.WithWhatAcquire
open Catalog

def words : List String := ["במה", "קונין"]

abbrev asked4657 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["במה"]) ∧
    (asked4657 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["קונין"]) ∧
    (asked4657 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WithWhatAcquire
