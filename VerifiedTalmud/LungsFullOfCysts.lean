import VerifiedTalmud.Catalog
/-! 48b:1. Lungs covered with cysts; the flag says whether he held them fit. He said nothing, treating them as fit. -/
namespace Talmud.LungsFullOfCysts
open Catalog

def words : List String := ["דגלדאי", "ואמרי", "לה", "בשוקא", "דרבנן", "חזי", "הנך", "דקיימן", "כנדי", "כנדי", "ולא", "אמר", "להו", "ולא", "מידי"]

abbrev objected2460 (fit : Bool) : Bool := !fit

theorem textualCase  :
    ((words.drop 5).take 5 = ["חזי", "הנך", "דקיימן", "כנדי", "כנדי"]) ∧
    (objected2460 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["ולא", "אמר", "להו", "ולא", "מידי"]) ∧
    (objected2460 true = false ∧ objected2460 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LungsFullOfCysts
