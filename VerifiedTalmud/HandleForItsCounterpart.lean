import VerifiedTalmud.Catalog
/-! 128b:1. Unresolved. Teiku. -/
namespace Talmud.HandleForItsCounterpart
open Catalog

def words : List String := ["מהו", "שתעשה", "יד", "לחברתה", "תיקו"]

abbrev resolved3243 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["מהו", "שתעשה", "יד", "לחברתה"]) ∧
    (resolved3243 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 1 = ["תיקו"]) ∧
    (resolved3243 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandleForItsCounterpart
