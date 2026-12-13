import VerifiedTalmud.Catalog

namespace Talmud.ParallelTimeTests
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 7:2:6–7.
MODELING: For the two acts as specified compare the unrestricted interpretation in both disputes with the reading tying both prohibitions to the positive eating time. This comparison does not identify the unnamed teachers. -/

def absolute (raw : Prop) (broken : Prop) := raw ∧ broken

def timed (eatingTime : Prop) (raw : Prop) (broken : Prop) := (raw ↔ eatingTime) ∧ (broken ↔ eatingTime)

theorem commonWindow (eatingTime : Prop) (raw : Prop) (broken : Prop) : timed eatingTime raw broken → (absolute raw broken ↔ eatingTime) := by
  unfold absolute timed at *
  grind

theorem mixedRuling (eatingTime : Prop) (raw : Prop) (broken : Prop) : ¬(raw ↔ broken) → ¬absolute raw broken ∧ ¬timed eatingTime raw broken := by
  unfold absolute timed at *
  grind

end Talmud.ParallelTimeTests
