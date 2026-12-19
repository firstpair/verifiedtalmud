import VerifiedTalmud.Catalog
/-! 19b:1. Purify. Pure. -/
namespace Talmud.RabbisPurify
open Catalog

def words : List String := ["וחכמים", "מטהרין"]

abbrev pure3616 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["וחכמים"]) ∧
    (pure3616 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["מטהרין"]) ∧
    (pure3616 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbisPurify
