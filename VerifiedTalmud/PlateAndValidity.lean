import VerifiedTalmud.Catalog

namespace Talmud.PlateAndValidity
open Catalog

/- SOURCE: Pesachim 78a:2–4.
MODELING: Compare two possible readings of Yose's refusal of frontplate relief for food. Treat blood as already tested and the food condition as disputed. The loose test is a proposed reply. -/

def twoParts (p : Person) (blood : Prop) (meat : Prop) (plate : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ blood ∧ (meat ∨ plate)

def single (p : Person) (blood : Prop) := p=Person.eliezer ∧ blood

theorem discriminatingCase (blood : Prop) (meat : Prop) (plate : Prop) : ¬plate → (single Person.eliezer blood ∧ ¬twoParts «rabbi-yehoshua-b-hananyah» blood meat plate ↔ blood ∧ ¬meat) := by
  unfold twoParts single at *
  grind

theorem whenReliefWouldMatter (blood : Prop) (meat : Prop) : ¬(twoParts «rabbi-yehoshua-b-hananyah» blood meat False ↔ twoParts «rabbi-yehoshua-b-hananyah» blood meat True) ↔ single Person.eliezer blood ∧ ¬meat := by
  unfold twoParts single at *
  grind

end Talmud.PlateAndValidity
