import VerifiedTalmud.Catalog
/-! 39b:1. Could protest. Not. -/
namespace Talmud.CouldProtestDidNot
open Catalog

def words : List String := ["התם", "שיש", "בידם", "למחות", "ולא", "מיחו"]

abbrev punished5438 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["התם", "שיש", "בידם", "למחות"]) ∧
    (punished5438 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["ולא", "מיחו"]) ∧
    (punished5438 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CouldProtestDidNot
