import VerifiedTalmud.Catalog
/-! 39b:1. Read with the dyed beard at the end of 39a. Assume the original shaft was dyed throughout and new material is undyed. In the two-direction model, stable dye permits the inference. Allow fading as a competing explanation at the root. The observation rules out growth away from the base only after excluding that explanation. -/
namespace Talmud.TheUndyedRootsOfTheBeard
open Catalog

def words : List String := ["עיקבי", "נימהון", "ש\"מ", "מלתחת", "רבי", "ש\"מ"]

abbrev newAtRoot1435 (baseGrowth initialDyeFaded : Bool) := baseGrowth || initialDyeFaded

theorem textualCase (f : Bool) :
    ((words.drop 0).take 5 = ["עיקבי", "נימהון", "ש\"מ", "מלתחת", "רבי"]) ∧
    (newAtRoot1435 true f ≠ newAtRoot1435 false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (g f : Bool) :
    ((words.drop 3).take 3 = ["מלתחת", "רבי", "ש\"מ"]) ∧
    ((newAtRoot1435 g f = true ∧ f = false) ↔ g = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases f <;> decide

end Talmud.TheUndyedRootsOfTheBeard
