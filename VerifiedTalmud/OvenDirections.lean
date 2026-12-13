import VerifiedTalmud.Catalog

namespace Talmud.OvenDirections
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 4:5:4.
MODELING: Restrict directional comparisons to immediate transfers within the festival. Keep the two reports involving Rav separate. Use the time comparison only for the two explicitly timed versions. -/

def immediate (p : Person) (viaAvun reverse : Prop) :=
  p = rav ∧ (viaAvun ∨ ¬ reverse)
def timed (p : Person) (weekday : Prop) :=
  p = rav ∧ ¬ weekday

theorem direction (r : Prop) :
    (immediate rav True r ∧ ¬ immediate rav False r) ↔ r := by
  simp [immediate]

theorem timing (night weekday : Prop) :
    (timed rav weekday ∧ ¬ (¬ night ∧ ¬ weekday)) ↔ night ∧ ¬ weekday := by
  simp [timed]
  <;> grind

theorem twoTests (r n : Prop) :
    (immediate rav False r ∧ ¬ n ∧ timed rav False) ↔ ¬ (r ∨ n) := by
  simp [immediate,timed]

end Talmud.OvenDirections
