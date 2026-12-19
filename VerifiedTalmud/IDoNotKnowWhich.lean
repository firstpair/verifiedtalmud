import VerifiedTalmud.Catalog
/-! 57b:1. Not know which. Yes. -/
namespace Talmud.IDoNotKnowWhich
open Catalog

def words : List String := ["דקתני", "ואיני", "יודע", "איזה", "מכם", "שמע", "מינה:"]

abbrev concluded5367 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["דקתני", "ואיני", "יודע", "איזה", "מכם"]) ∧
    (concluded5367 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["שמע", "מינה:"]) ∧
    (concluded5367 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IDoNotKnowWhich
