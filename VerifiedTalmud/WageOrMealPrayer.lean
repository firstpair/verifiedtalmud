import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WageOrMealPrayer
open Catalog

/- SOURCE: Berakhot 16a:14–17.
MODELING: Compare the proposed common attribution to Gamliel under the English identification of which group says the abbreviated form. Restrict to the two payment arrangements. -/

def report (p : Person) (wages : Prop) (mealOnly : Prop) (abridged : Prop) := p=«rabban-gamliel» ∧ (wages → abridged) ∧ (mealOnly → ¬abridged)

def attribution15 : List String := ["והתניא", "מעין", "י\"ח", "אמר", "רב", "ששת", "לא", "קשיא", "הא", "ר\"ג", "הא", "ר'", "יהושע"]

def participant (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((attribution15.drop 3).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution15.drop 10).take 3 = ["הא", "ר'", "יהושע"]) else
  false

theorem noDualAssignment (wages : Prop) (mealOnly : Prop) (abridged : Prop) : (participant «rav-sheshet» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true) ∧
    (report «rabban-gamliel» wages mealOnly abridged → ¬(wages ∧ mealOnly)) := by
  refine ⟨by decide, ?_⟩
  unfold report at *
  grind

theorem recoveringCompensation (wages : Prop) (mealOnly : Prop) (abridged : Prop) : (participant «rav-sheshet» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true) ∧
    (report «rabban-gamliel» wages mealOnly abridged → wages ∨ mealOnly → (abridged ↔ wages) ∧ (¬abridged ↔ mealOnly)) := by
  refine ⟨by decide, ?_⟩
  unfold report at *
  grind

end Talmud.WageOrMealPrayer
