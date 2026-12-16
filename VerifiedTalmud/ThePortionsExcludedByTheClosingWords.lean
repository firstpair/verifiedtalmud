import VerifiedTalmud.Catalog
/-! 70a:1. The preceding page identifies the separated portions of the peace offering in the case of the priest’s daughter. The two-word continuation completes the preceding interpretation. The status of other foods is outside this list. -/
namespace Talmud.ThePortionsExcludedByTheClosingWords
open Catalog

def words : List String := ["לא", "תאכל"]

abbrev excluded676 := ["breast","thigh"]

theorem textualCase  :
    ((words.drop 0).take 2 = ["לא", "תאכל"]) ∧
    ("breast" ∈ excluded676 ∧ "thigh" ∈ excluded676) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 2 = ["לא", "תאכל"]) ∧
    (excluded676.length = 2 ∧ "teruma" ∉ excluded676) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePortionsExcludedByTheClosingWords
