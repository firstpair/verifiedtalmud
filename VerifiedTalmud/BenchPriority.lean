import VerifiedTalmud.Catalog

namespace Talmud.BenchPriority
open Catalog

/- SOURCE: Shabbat 129a:11–12.
MODELING: Formalize Abaye’s property objection and Rabba’s priority for avoiding bodily harm. Explicitly assume priority overrides property loss only when no alternative exists. -/

def challenge (p : Person) (waste : Prop) := p=abaye ∧ waste

def priority (p : Person) (waste : Prop) (harm : Prop) (alternative : Prop) := p=«rabbah-b-nachmani» ∧ (¬waste ∨ (harm ∧ ¬alternative))

theorem conflictDomain (waste : Prop) (harm : Prop) (alternative : Prop) : challenge abaye waste ∧ priority «rabbah-b-nachmani» waste harm alternative ↔ waste ∧ harm ∧ ¬alternative := by
  unfold challenge priority at *
  grind

theorem escapeRoute (waste : Prop) (harm : Prop) (alternative : Prop) : harm → ¬priority «rabbah-b-nachmani» waste harm alternative → challenge abaye waste ∧ alternative := by
  unfold challenge priority at *
  grind

end Talmud.BenchPriority
