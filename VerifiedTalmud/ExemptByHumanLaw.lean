import VerifiedTalmud.Catalog
/-! 29a:1. Exempt. Liable. -/
namespace Talmud.ExemptByHumanLaw
open Catalog

def words : List String := ["פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים"]

abbrev heaven4039 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["פטור", "מדיני", "אדם"]) ∧
    (heaven4039 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["וחייב", "בדיני", "שמים"]) ∧
    (heaven4039 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExemptByHumanLaw
