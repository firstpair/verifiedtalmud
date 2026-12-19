import VerifiedTalmud.Catalog
/-! 37b:1. Taking. Making. -/
namespace Talmud.OwnerTakingOrPriestMaking
open Catalog

def words : List String := ["אלא", "אי", "בלקיחת", "בעלים", "אי", "בעשיית", "כהן"]

abbrev asked5278 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אלא", "אי", "בלקיחת", "בעלים"]) ∧
    (asked5278 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["אי", "בעשיית", "כהן"]) ∧
    (asked5278 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OwnerTakingOrPriestMaking
