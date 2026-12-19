import VerifiedTalmud.Catalog
/-! 5a:1. Yes. They decided. -/
namespace Talmud.AndTheyRuled
open Catalog

def words : List String := ["ופסקו"]

abbrev ruled3779 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ופסקו"]) ∧
    (ruled3779 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["ופסקו"]) ∧
    (ruled3779 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AndTheyRuled
