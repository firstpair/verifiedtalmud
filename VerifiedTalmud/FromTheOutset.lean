import VerifiedTalmud.Catalog

namespace Talmud.FromTheOutset
open Catalog

/- SOURCE: Menachot 109b:4.
MODELING: Use Sheshet’s proposed reading of repentance from the outset. Compare it to a hypothetical test also crediting later repentance. -/

def reading (p : Person) (unwitting : Prop) (accepted : Prop) := p=«rav-sheshet» ∧ (accepted ↔ unwitting)

def expanded (unwitting : Prop) (accepted : Prop) (repentedLater : Prop) := accepted ↔ unwitting ∨ repentedLater

theorem differentConsequences (unwitting : Prop) (accepted : Prop) (repentedLater : Prop) : ¬(reading «rav-sheshet» unwitting accepted ↔ expanded unwitting accepted repentedLater) ↔ ¬unwitting ∧ repentedLater := by
  unfold reading expanded at *
  grind

theorem inferenceFromRejection (repentedLater : Prop) : reading «rav-sheshet» False False ∧ (repentedLater → ¬expanded False False repentedLater) := by
  unfold reading expanded at *
  grind

end Talmud.FromTheOutset
