import VerifiedTalmud.Catalog

namespace Talmud.HabitPresumption
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 1:1:11.
MODELING: Count completed days since the change. Yohanan’s first thirty days favor the habitual wording in doubt, thereafter the current requirement. This is not the separate diaspora date. -/

def habit (p : Person) (elapsed : Nat) := p=«rabbi-yochanan-b-napacha» ∧ elapsed<30

theorem lastOldDay (elapsed : Nat) : habit «rabbi-yochanan-b-napacha» elapsed ∧ ¬habit «rabbi-yochanan-b-napacha» (elapsed+1) ↔ elapsed=29 := by
  unfold habit at *
  grind

theorem remainingInterval (elapsed : Nat) (delay : Nat) : habit «rabbi-yochanan-b-napacha» elapsed → (¬habit «rabbi-yochanan-b-napacha» (elapsed+delay) ↔ 30-elapsed≤delay) := by
  unfold habit at *
  grind

end Talmud.HabitPresumption
