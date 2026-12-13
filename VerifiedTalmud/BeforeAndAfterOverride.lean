import VerifiedTalmud.Catalog

namespace Talmud.BeforeAndAfterOverride
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 6:3:6.
MODELING: Test Rabbi Eliezer's extension for preparations against Rabbi Akiva's distinction between prior feasibility and a principal act already overriding Sabbath. Restrict the objection to tasks possible in advance. -/

def extension (p : Person) (overrideAllowed : Prop) := p=Person.eliezer ∧ overrideAllowed

def objection (p : Person) (priorPossible : Prop) (already : Prop) (overrideAllowed : Prop) := p=Person.akiva ∧ (priorPossible ∧ ¬already → ¬overrideAllowed)

theorem distinguishingCase (priorPossible : Prop) (already : Prop) (overrideAllowed : Prop) : extension Person.eliezer overrideAllowed → (¬objection Person.akiva priorPossible already overrideAllowed ↔ priorPossible ∧ ¬already) := by
  unfold extension objection at *
  grind

theorem whyLaterActsDiffer (priorPossible : Prop) (already : Prop) (overrideAllowed : Prop) : priorPossible → overrideAllowed → (extension Person.eliezer overrideAllowed ∧ objection Person.akiva priorPossible already overrideAllowed ↔ already) := by
  unfold extension objection at *
  grind

end Talmud.BeforeAndAfterOverride
