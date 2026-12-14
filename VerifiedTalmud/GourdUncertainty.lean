import VerifiedTalmud.Catalog

namespace Talmud.GourdUncertainty
open Catalog

/- SOURCE: Chullin 36a:4.
MODELING: Yes and no mean affirmative and negative determinations. Suspension grants neither. Shimon's alternative is applied to a gourd whose only proposed ground is blood. -/

def affirm (p : Person) (yes : Prop) (no : Prop) := p=rabi ∧ yes ∧ ¬no

def deny (p : Person) (yes : Prop) (no : Prop) := p=«shimon-bar-yochai» ∧ no ∧ ¬yes

def hold (yes : Prop) (no : Prop) := ¬yes ∧ ¬no

theorem threeOutcomes (yes : Prop) (no : Prop) : ¬(yes ∧ no) → (hold yes no ↔ ¬affirm rabi yes no ∧ ¬deny «shimon-bar-yochai» yes no) := by
  unfold affirm deny hold at *
  grind

theorem lossOfInformation (yes : Prop) (no : Prop) : ¬yes → ((deny «shimon-bar-yochai» yes no ↔ no) ∧ (hold yes no ↔ ¬no)) := by
  unfold deny hold at *
  grind

end Talmud.GourdUncertainty
