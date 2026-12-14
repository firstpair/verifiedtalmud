import VerifiedTalmud.Catalog
/-! 146b:1. The flags mark the some-say view and an existing hole. Sometimes the hole was never fitted and enlarging it would make it anew. The halakha follows the some-say view, so one may not enlarge even an existing hole; only on the other view is it allowed. -/
namespace Talmud.HalakhaLikeSomeSay
open Catalog

def words : List String := ["משום", "ריחשא", "וי\"א", "אין", "מוסיפים", "זימנין", "דלא", "תקניה", "מעיקרא", "ואתי", "לארוחי", "ביה", "דרש", "רב", "נחמן", "משום", "רבי", "יוחנן", "הלכה", "כיש", "אומרים:"]

abbrev mayEnlarge (followSomeSay existingHole : Bool) : Bool := !followSomeSay && existingHole

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 12).take 3 = ["דרש", "רב", "נחמן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 3 = ["משום", "רבי", "יוחנן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 7 = ["זימנין", "דלא", "תקניה", "מעיקרא", "ואתי", "לארוחי", "ביה"]) ∧
    (mayEnlarge true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 4 = ["רבי", "יוחנן", "הלכה", "כיש"]) ∧
    (mayEnlarge false true = true ∧ mayEnlarge true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.HalakhaLikeSomeSay
