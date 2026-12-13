import VerifiedTalmud.Catalog

namespace Talmud.HaughtinessInference
open Catalog

/- SOURCE: Pesachim 66b:6.
MODELING: Formalize Rav's conditionals illustrated by Hillel and Deborah. Keep the losses distinct and avoid treating them as proof of a cause. -/

def rule (p : Person) (boasts : Prop) (wise : Prop) (prophet : Prop) (wisdomLost : Prop) (prophecyLost : Prop) := p=rav ∧ (boasts ∧ wise → wisdomLost) ∧ (boasts ∧ prophet → prophecyLost)

theorem survivingAbility (boasts : Prop) (wise : Prop) (prophet : Prop) (wisdomLost : Prop) (prophecyLost : Prop) : rule rav boasts wise prophet wisdomLost prophecyLost → (wise ∧ ¬wisdomLost) ∨ (prophet ∧ ¬prophecyLost) → ¬boasts := by
  unfold rule at *
  grind

theorem jointCase (boasts : Prop) (wise : Prop) (prophet : Prop) (wisdomLost : Prop) (prophecyLost : Prop) : wise → prophet → (rule rav boasts wise prophet wisdomLost prophecyLost ↔ (boasts → wisdomLost ∧ prophecyLost)) := by
  unfold rule at *
  grind

end Talmud.HaughtinessInference
