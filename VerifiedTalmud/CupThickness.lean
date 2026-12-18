import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 21a:2. MEASURES Abaye gives three pairs of capacity and material weight. No rule is extrapolated to other cups. -/
namespace Talmud.CupThickness
open Catalog

def specimen (p : Person) (tiberian : Bool) (capacity weight : Nat) :=
  p = «abaye» ∧ ((tiberian = false ∧ ((capacity = 1 ∧ weight = 100) ∨
    (capacity = 2 ∧ weight = 200))) ∨ (tiberian = true ∧ capacity = 2 ∧ weight = 100))

def attribution2 : List String := ["אמר", "רב", "יצחק", "בר", "אבודימי", "וכולן", "אין", "בודקין", "אותן", "אלא", "בכוס", "טבריא", "פשוט", "מאי", "טעמא", "אמר", "אביי", "של", "כל", "העולם", "כולו", "מחזיק", "לוג", "עושין", "אותו", "ממנה", "שני", "לוגין", "עושין", "אותו", "ממאתים", "כוס", "טבריא", "פשוט", "אפי'", "מחזיק", "שני", "לוגין", "עושין", "אותו", "ממנה", "ואיידי", "דקליש", "ידיע", "ביה", "טפי"]

def participant (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((attribution2.drop 1).take 4 = ["רב", "יצחק", "בר", "אבודימי"]) else
  false

theorem equalWeight (x y w : Nat) :
    (participant «rav-yitzhak-b-avudimi» = true) ∧
    ((specimen «abaye» false x w ∧ specimen «abaye» true y w) ↔ x = 1 ∧ y = 2 ∧ w = 100) := by
  refine ⟨by decide, ?_⟩
  simp [specimen]; omega

theorem equalSize (l x y : Nat) (a : specimen «abaye» false l x) (b : specimen «abaye» true l y) :
    (participant «rav-yitzhak-b-avudimi» = true) ∧
    (x = 2*y ∧ l = 2) := by
  refine ⟨by decide, ?_⟩
  simp [specimen] at a b; omega

theorem identify (kind : Bool) (l w : Nat) (h : specimen «abaye» kind l w) :
    (participant «rav-yitzhak-b-avudimi» = true) ∧
    (kind = true ↔ w < 100*l) := by
  refine ⟨by decide, ?_⟩
  cases kind <;> simp [specimen] at * <;> omega

end Talmud.CupThickness
