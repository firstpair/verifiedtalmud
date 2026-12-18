import VerifiedTalmud.Catalog
/-! 24b:1. The flag says whether a person made it. Made by a person. -/
namespace Talmud.MadeByAPerson
open Catalog

def words : List String := ["הרי", "עשויה", "בידי", "אדם:"]

abbrev fit3230 (manMade : Bool) : Bool := manMade

theorem textualCase  :
    ((words.drop 0).take 1 = ["הרי"]) ∧
    (fit3230 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["עשויה", "בידי", "אדם:"]) ∧
    (fit3230 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MadeByAPerson
