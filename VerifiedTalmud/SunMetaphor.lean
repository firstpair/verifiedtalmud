import VerifiedTalmud.Catalog

namespace Talmud.SunMetaphor
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 8:8:2.
MODELING: Ishmael reads sunshine as a simile for known peace rather than literal daytime. Compare whether the phrase applies on these two readings only. -/

def sunMetaphor (p : Person) (day : Prop) (peace : Prop) := p=«rabbi-yishmael-b-elisha» ∧ ((peace ∧ ¬day) ∨ (day ∧ ¬peace))

theorem criterion (peace : Prop) : sunMetaphor «rabbi-yishmael-b-elisha» False peace ↔ peace := by
  unfold sunMetaphor at *
  grind

theorem consequence (day : Prop) (peace : Prop) : ¬sunMetaphor «rabbi-yishmael-b-elisha» day peace ↔ (day ↔ peace) := by
  unfold sunMetaphor at *
  grind

end Talmud.SunMetaphor
