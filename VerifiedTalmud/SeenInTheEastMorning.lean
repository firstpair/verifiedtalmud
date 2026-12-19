import VerifiedTalmud.Catalog
/-! 24b:14. Two. Morning in east. -/
namespace Talmud.SeenInTheEastMorning
open Catalog

def words : List String := ["מתני׳", "מעשה", "שבאו", "שנים", "ואמרו", "ראינוהו", "שחרית", "במזרח"]

abbrev east4530 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 3 = ["מעשה", "שבאו", "שנים"]) ∧
    (east4530 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["ואמרו", "ראינוהו", "שחרית", "במזרח"]) ∧
    (east4530 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeenInTheEastMorning
