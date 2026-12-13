import VerifiedTalmud.Catalog

namespace Talmud.BreadAlternative
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 4:8:1–3.
MODELING: Compare the personal presence route for a person in a position to establish an eruv, assuming all other conditions met. Presence lasts to nightfall. Use bread only as a possible substitute for someone wealthy, not as a requirement under Judah. -/

def feet (p : Person) (poor went waited : Prop) :=
  (poor ∨ p=«rabbi-yehudah-b-ilai») ∧ went ∧ waited

theorem gap (p w t : Prop) :
    (feet «rabbi-yehudah-b-ilai» p w t ∧ ¬feet «rabbi-meir» p w t) ↔ ¬p ∧ w ∧ t := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold feet
  grind

theorem atHome (p t : Prop) :
    ¬feet «rabbi-meir» p False t ∧ ¬feet «rabbi-yehudah-b-ilai» p False t := by
  simp [feet]

theorem alternative (w t b : Prop) :
    ((b ∨ feet «rabbi-yehudah-b-ilai» False w t) ∧ ¬(b ∨ feet «rabbi-meir» False w t))
      ↔ ¬b ∧ w ∧ t := by
  have h := gap False w t
  grind

end Talmud.BreadAlternative
