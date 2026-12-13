import VerifiedTalmud.Catalog

namespace Talmud.PressConcession
open Catalog

/- SOURCE: Pesachim 21a:2–5.
MODELING: For one se’ah above a press use Yose ben Hanina’s distinction up to the stated hundred-unit case. Separate the ability to rescue a quarter-log from the threshold. Follow Rava’s reversal of who concedes. -/

def passive (p : Person) (ordinary : Nat) (rescue : Prop) :=
 p=«rabbi-yose-b-chanina» ∧ ordinary=100 ∧ ¬rescue

theorem edge (a : Nat) (r : Prop) : passive «rabbi-yose-b-chanina» (a+1) r ↔ a=99 ∧ ¬r := by
  unfold passive at *
  grind

theorem failure (a : Nat) (r : Prop) (k : a≤100) : ¬passive «rabbi-yose-b-chanina» a r ↔ a<100 ∨ r := by
  unfold passive at *
  grind

end Talmud.PressConcession
