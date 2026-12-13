import VerifiedTalmud.Catalog

namespace Talmud.RedemptionClassification
open Catalog

/- SOURCE: Chullin 74b:10–11.
MODELING: Compare the legal classification behind Meir's clear case with the alternative evidence from mobility in the Sages' case. Treat the competing criteria as candidate rules, without resolving the dilemma. -/

def legal (separateRequirement : Prop) (eligible : Prop) := eligible ↔ separateRequirement

def physical (mobile : Prop) (eligible : Prop) := eligible ↔ mobile

def clearCase (p : Person) (separateRequirement : Prop) (eligible : Prop) := p=«rabbi-meir» ∧ separateRequirement ∧ eligible

theorem disputedClassification (separateRequirement : Prop) (mobile : Prop) (eligible : Prop) : mobile → (¬(legal separateRequirement eligible ↔ physical mobile eligible) ↔ ¬separateRequirement) := by
  unfold legal physical at *
  grind

theorem whyTheClearCaseCannotDecide (separateRequirement : Prop) (mobile : Prop) (eligible : Prop) : clearCase «rabbi-meir» separateRequirement eligible → mobile → legal separateRequirement eligible ∧ physical mobile eligible := by
  unfold legal physical clearCase at *
  grind

end Talmud.RedemptionClassification
