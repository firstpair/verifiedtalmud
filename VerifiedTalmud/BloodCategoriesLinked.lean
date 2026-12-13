import VerifiedTalmud.Catalog

namespace Talmud.BloodCategoriesLinked
open Catalog

/- SOURCE: Chullin 74b:7–9.
MODELING: In the interpretation offered before Rav Pappa, track Rabbi Yehuda's linkage of the two liabilities. A prohibition by itself does not entail the stronger consequence. -/

def link (p : Person) (primary : Prop) (secondary : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (primary → secondary) ∧ (¬primary → ¬secondary)

def weaker (primary : Prop) (forbidden : Prop) := forbidden ∧ ¬primary

theorem sharedExclusion (primary : Prop) (secondary : Prop) (forbidden : Prop) : link «rabbi-yehudah-b-ilai» primary secondary → weaker primary forbidden → forbidden ∧ ¬(primary ∨ secondary) := by
  unfold link weaker at *
  grind

theorem failedRebuttal (primary : Prop) (secondary : Prop) (forbidden : Prop) : link «rabbi-yehudah-b-ilai» primary secondary → (forbidden ∧ secondary ↔ forbidden ∧ primary) := by
  unfold link at *
  grind

end Talmud.BloodCategoriesLinked
