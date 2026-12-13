import VerifiedTalmud.Catalog

namespace Talmud.PitGesture
open Catalog
set_option autoImplicit false

/- A report records positive actions, not a denial of omitted gestures. -/
def describes (p : Person) (behind turn : Prop) :=
  behind ∧ (p = «rabbi-zechariah-b-avkolas» → turn)

theorem extension (b t : Prop) :
    describes «rav-pappa» b t ∧ ¬describes «rabbi-zechariah-b-avkolas» b t ↔ b ∧ ¬t := by
  simp [describes,show «rav-pappa» ≠ «rabbi-zechariah-b-avkolas» by decide]
  grind

theorem compatible (b t : Prop) :
    describes «rabbi-zechariah-b-avkolas» b t →
    describes «rav-pappa» b t := by
  simp [describes,show «rav-pappa» ≠ «rabbi-zechariah-b-avkolas» by decide]
  grind

end Talmud.PitGesture
