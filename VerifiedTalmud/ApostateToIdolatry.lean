import VerifiedTalmud.Catalog
/-! 69b:1. He is. An apostate to idolatry. -/
namespace Talmud.ApostateToIdolatry
open Catalog

def words : List String := ["עד", "דהוי", "מומר", "לעבודת", "כוכבים"]

abbrev renounce3929 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["עד"]) ∧
    (renounce3929 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["דהוי", "מומר", "לעבודת", "כוכבים"]) ∧
    (renounce3929 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ApostateToIdolatry
