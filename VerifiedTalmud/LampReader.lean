import VerifiedTalmud.Catalog

namespace Talmud.LampReader
open Catalog

/- SOURCE: Shabbat 12b:5.
MODELING: Use Abba’s qualification of Rava’s lamp exception for one who behaves as an ordinary student in study. Leave the two versions of Ishmael’s action separate. -/

def exceptionCase (r p : Person) (important ordinary : Prop) := r=«rabbi-abba» ∧ p=rava ∧ important ∧ ¬ordinary

theorem gap (a o : Prop) : a ∧ ¬exceptionCase «rabbi-abba» rava a o ↔ a ∧ o := by
  unfold exceptionCase at *
  grind

theorem pair (a b : Prop) : (exceptionCase «rabbi-abba» rava True a ↔ exceptionCase «rabbi-abba» rava True b) ↔ (a ↔ b) := by
  unfold exceptionCase at *
  grind

end Talmud.LampReader
