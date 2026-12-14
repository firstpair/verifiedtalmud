import VerifiedTalmud.Catalog
/-! 111b:15. Whether he placed it outside first or inside first, he is liable for the placement outside. The flags say some was placed outside and that all of the blood was fit for inside. Because the whole of the blood was fit to be placed inside. Without that, or without a placement outside, there is no liability. -/
namespace Talmud.BloodPlacedOutsideAndInside
open Catalog

def words : List String := ["מתני׳", "חטאת", "שקבל", "דמה", "בכוס", "אחד", "נתן", "בחוץ", "וחזר", "ונתן", "בפנים", "בפנים", "וחזר", "ונתן", "בחוץ", "חייב", "שכולו", "ראוי", "בפנים"]

abbrev liableOutside (placedOutside allFitInside : Bool) : Bool := placedOutside && allFitInside

theorem textualCase  :
    ((words.drop 6).take 5 = ["נתן", "בחוץ", "וחזר", "ונתן", "בפנים"]) ∧
    (liableOutside true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 16).take 3 = ["שכולו", "ראוי", "בפנים"]) ∧
    (liableOutside true false = false ∧ liableOutside false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BloodPlacedOutsideAndInside
