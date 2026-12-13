import VerifiedTalmud.Catalog

namespace Talmud.DeferredFifth
open Catalog

/- SOURCE: Bava Metzia 54a:7–10.
MODELING: Separate the suggested defect in redemption from Pappa's alternative practical safeguard against negligence. Guard represents an operative concern, not occurrence of actual negligence. -/

def defect (p : Person) (principal : Prop) (fifth : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ principal ∧ fifth

def precaution (p : Person) (principal : Prop) (fifth : Prop) (guard : Prop) := p=«rav-pappa» ∧ principal ∧ (fifth ∨ ¬guard)

def lenient (p : Person) (principal : Prop) := p=Person.eliezer ∧ principal

theorem diagnosticCase (principal : Prop) (fifth : Prop) (guard : Prop) : ¬(defect «rabbi-yehoshua-b-hananyah» principal fifth ↔ precaution «rav-pappa» principal fifth guard) ↔ principal ∧ ¬fifth ∧ ¬guard := by
  unfold defect precaution at *
  grind

theorem whichModelTheSafeguardSelects (principal : Prop) (fifth : Prop) (guard : Prop) : (guard → (precaution «rav-pappa» principal fifth guard ↔ defect «rabbi-yehoshua-b-hananyah» principal fifth)) ∧ (¬guard → (precaution «rav-pappa» principal fifth guard ↔ lenient Person.eliezer principal)) := by
  unfold defect precaution lenient at *
  grind

end Talmud.DeferredFifth
