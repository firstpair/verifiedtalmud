import VerifiedTalmud.Catalog
/-! 60a:11. Use two nonoverlapping amounts, exposed and concealed. This test excludes concealed property from the combined loss under the reading here. Hold all other conditions fixed. The principle concerns exposure across kinds of property. -/
namespace Talmud.StandingGrainAndTheVisibilityCondition
open Catalog

def words : List String := ["קמה", "למה", "לי", "מה", "קמה", "בגלוי", "אף", "כל", "בגלוי"]

abbrev passes117 (exposed hidden : Nat) := exposed + hidden - hidden

theorem textualCase (e h : Nat) :
    ((words.drop 0).take 6 = ["קמה", "למה", "לי", "מה", "קמה", "בגלוי"]) ∧
    (passes117 e h = e) := by
  refine ⟨by decide, ?_⟩
  unfold passes117
  omega

theorem consequence (e h k : Nat) :
    ((words.drop 6).take 3 = ["אף", "כל", "בגלוי"]) ∧
    (passes117 e (h + k) = passes117 e h ∧ passes117 0 k = 0) := by
  refine ⟨by decide, ?_⟩
  unfold passes117
  omega

end Talmud.StandingGrainAndTheVisibilityCondition
