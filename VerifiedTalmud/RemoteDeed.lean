import VerifiedTalmud.Catalog

namespace Talmud.RemoteDeed
open Catalog

/- SOURCE: Kiddushin 27a:3–4.
MODELING: Huna’s prewritten deed follows the land wherever located. Contrast only the proposed requirement of physical presence for ordinary movable property. The passage denies that the deed proves a general rule. -/

def follows (p : Person) (held : Prop) (deed : Prop) (nearby : Prop) := p=«rav-huna» ∧ (held ∧ (deed ∨ nearby))

theorem criterion (held : Prop) (deed : Prop) (nearby : Prop) (h : ¬nearby) : follows «rav-huna» held deed nearby ↔ held ∧ deed := by
  unfold follows at *
  grind

theorem consequence (held : Prop) (deed : Prop) (nearby : Prop) : follows «rav-huna» held deed True ∧ ¬follows «rav-huna» held deed nearby ↔ held ∧ ¬deed ∧ ¬nearby := by
  unfold follows at *
  grind

end Talmud.RemoteDeed
