import VerifiedTalmud.Catalog
/-! 31b:15. A question is raised; the flag says so. Before the Sages. -/
namespace Talmud.ADilemmaWasRaised
open Catalog

def words : List String := ["איבעיא", "להו"]

abbrev raised2533 (asked : Bool) : Bool := asked

theorem textualCase  :
    ((words.drop 0).take 1 = ["איבעיא"]) ∧
    (raised2533 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["להו"]) ∧
    (raised2533 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ADilemmaWasRaised
