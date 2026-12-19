import VerifiedTalmud.Catalog
/-! 106a:1. Yes. East of Jerusalem. -/
namespace Talmud.EastOfJerusalem
open Catalog

def words : List String := ["אף", "כאן", "למזרחה", "של", "ירושלים"]

abbrev direction3753 : String := "east"

theorem textualCase  :
    ((words.drop 0).take 2 = ["אף", "כאן"]) ∧
    (direction3753 = "east") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["למזרחה", "של", "ירושלים"]) ∧
    (direction3753 = "east") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EastOfJerusalem
