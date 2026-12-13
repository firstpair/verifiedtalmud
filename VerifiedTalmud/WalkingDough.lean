import VerifiedTalmud.Catalog

namespace Talmud.WalkingDough
open Catalog

/- SOURCE: Pesachim 46a:7–9.
MODELING: For dough with uncertain signs use the leavened comparator when present, and Reish Lakish’s walking-time benchmark only when there is no comparable dough. Treat completion of the walk as inclusive. -/

def triggered (p : Person) (similar leavened : Prop) (elapsed walk : Nat) :=
 (similar ∧ leavened) ∨ (¬similar ∧ p=«rabbi-shimon-b-lakish» ∧ walk≤elapsed)

theorem cross (s l : Prop) (e w k : Nat) : ¬triggered «rabbi-shimon-b-lakish» s l e w ∧ triggered «rabbi-shimon-b-lakish» s l (e+k) w ↔ ¬s ∧ e<w ∧ w≤e+k := by
  unfold triggered at *
  grind

theorem agree (l : Prop) (e w : Nat) : (triggered «rabbi-shimon-b-lakish» True l e w ↔ triggered «rabbi-shimon-b-lakish» False l e w) ↔ (l ↔ w≤e) := by
  unfold triggered at *
  grind

end Talmud.WalkingDough
