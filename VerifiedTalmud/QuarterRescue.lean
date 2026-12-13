import VerifiedTalmud.Catalog

namespace Talmud.QuarterRescue
open Catalog

/- SOURCE: Pesachim 20b:13–15.
MODELING: Use the broken-barrel case with a fixed risk of loss. Express a quarter-log in arbitrary positive units. Compare active impurification below the shared rescue threshold. -/

def active (p : Person) (available quarter : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ available<quarter

theorem gap (n q : Nat) : active «rabbi-yehoshua-b-hananyah» n q ∧ ¬active Person.eliezer n q ↔ n<q := by
  have ne : Person.eliezer ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold active; grind

theorem edge (n q : Nat) : active «rabbi-yehoshua-b-hananyah» n q ∧ ¬active «rabbi-yehoshua-b-hananyah» (n+1) q ↔ q=n+1 := by
  unfold active at *
  grind

end Talmud.QuarterRescue
