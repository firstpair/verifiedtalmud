import VerifiedTalmud.Catalog

namespace Talmud.FlavorAndExceptions
open Catalog

/- SOURCE: Avodah Zarah 73b:11–13.
MODELING: Assume positive admixture. Special denotes tevel or libation wine. Compare Rav and Samuel with Yohanan and Lakish. -/

def broad (p : Person) (same : Prop) (taste : Prop) := p=rav ∧ (same ∨ taste)

def limited (p : Person) (same : Prop) (special : Prop) (taste : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (taste ∨ (same ∧ special))

theorem disagreementClass (same : Prop) (special : Prop) (taste : Prop) : broad rav same taste ∧ ¬limited «rabbi-yochanan-b-napacha» same special taste ↔ same ∧ ¬special ∧ ¬taste := by
  unfold broad limited at *
  grind

theorem whyExceptionalExamplesCannotDecide (same : Prop) (special : Prop) : (∀ t : Prop, broad rav same t ↔ limited «rabbi-yochanan-b-napacha» same special t) ↔ ¬same ∨ special := by
  unfold broad limited
  constructor
  · intro h; have a := h False; grind
  · grind

end Talmud.FlavorAndExceptions
