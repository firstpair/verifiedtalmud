import VerifiedTalmud.Catalog

namespace Talmud.DetachedStages
open Catalog

/- SOURCE: Gittin 4a:3.
MODELING: Use Ashi’s attribution to Judah. Assume writing precedes signing and the material remains detached from a specified time. -/

def passes (r p : Person) (detach write sign : Nat) := r=«rav-ashi» ∧ p=«rabbi-yehudah-b-ilai» ∧ detach≤write ∧ detach≤sign

theorem first (d w s : Nat) (h : w≤s) : passes «rav-ashi» «rabbi-yehudah-b-ilai» d w s ↔ d≤w := by
  unfold passes at *
  grind

theorem gap (d w s : Nat) : d≤s ∧ ¬passes «rav-ashi» «rabbi-yehudah-b-ilai» d w s ↔ w<d ∧ d≤s := by
  unfold passes at *
  grind

end Talmud.DetachedStages
