import VerifiedTalmud.Catalog
/-! 123b:13. The first flag marks a hide as against a garment; the second marks Rabbi Yoḥanan’s view against Reish Lakish’s. A hide stays impure exactly when it counts as repairable, which Rabbi Yoḥanan denies. -/
namespace Talmud.TornHideAndGarment
open Catalog

def words : List String := ["אמר", "ריש", "לקיש", "לא", "שנו", "אלא", "טלית", "אבל", "עור", "חלים", "ורבי", "יוחנן", "אמר", "אפי'", "עור", "נמי", "לא", "חלים"]

abbrev pureAfterTear (isHide followsYohanan : Bool) := !isHide || followsYohanan
abbrev repairable (isHide followsYohanan : Bool) := isHide && !followsYohanan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 4 = ["אמר", "ריש", "לקיש", "לא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 7 = ["לא", "שנו", "אלא", "טלית", "אבל", "עור", "חלים"]) ∧
    (pureAfterTear true y = y ∧ pureAfterTear false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (h y : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 5 = ["אפי'", "עור", "נמי", "לא", "חלים"]) ∧
    (repairable h y = !(pureAfterTear h y)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases y <;> decide

end Talmud.TornHideAndGarment
