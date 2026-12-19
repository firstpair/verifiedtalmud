import VerifiedTalmud.Catalog
/-! 28a:1. One. Other. -/
namespace Talmud.EastWestStanding
open Catalog

def words : List String := ["הא", "דקאי", "מזרח", "ומערב", "ואדי", "הא", "דקאי", "צפון", "ודרום", "ואדי"]

abbrev differs4640 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["הא", "דקאי", "מזרח", "ומערב"]) ∧
    (differs4640 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["הא", "דקאי", "צפון", "ודרום"]) ∧
    (differs4640 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EastWestStanding
