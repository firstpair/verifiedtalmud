import VerifiedTalmud.Catalog
/-! 84a:1. The flags mark a meal offering that came with an animal offering and the view of Rabban Gamliel and Rabbi Yehoshua. On their view it does not descend. On everyone else’s view it descends; a meal offering brought by itself descends on all views. -/
namespace Talmud.MealOfferingThatAscended
open Catalog

def words : List String := ["תרד", "מנחה", "הבאה", "עם", "הזבח", "לדברי", "ר\"ג", "ורבי", "יהושע", "לא", "תרד", "לדברי", "כולן", "תרד"]

abbrev mealDescends (withAnimal gamlielView : Bool) : Bool := !(withAnimal && gamlielView)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 6).take 1 = ["ר\"ג"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 7).take 2 = ["ורבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 5 = ["לדברי", "ר\"ג", "ורבי", "יהושע", "לא"]) ∧
    (mealDescends true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 11).take 3 = ["לדברי", "כולן", "תרד"]) ∧
    (mealDescends true false = true ∧ mealDescends false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.MealOfferingThatAscended
