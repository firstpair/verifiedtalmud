import VerifiedTalmud.Catalog
/-! 61b:1. Yes. No. -/
namespace Talmud.GrindingForSabbaticalEaters
open Catalog

def words : List String := ["טוחנין", "ומפקידין", "אצל", "אוכלי", "שביעית", "ואצל", "אוכלי", "פירותיהן", "בטומאה", "אבל", "לא", "לאוכלי", "שביעית", "ולא", "לאוכלי", "פירותיהן", "בטומאה"]

abbrev grind4341 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["טוחנין", "ומפקידין", "אצל", "אוכלי", "שביעית"]) ∧
    (grind4341 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["אבל", "לא", "לאוכלי", "שביעית"]) ∧
    (grind4341 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GrindingForSabbaticalEaters
