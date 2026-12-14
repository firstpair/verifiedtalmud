import VerifiedTalmud.Catalog

namespace Talmud.InclusiveOmerDay
open Catalog
set_option autoImplicit false

def restriction (p : Person) (d : Nat) (t : Prop) := (p=«rabbi-yehudah-b-ilai» ∨ p=«rabban-yochanan-b-zakkai») ∧ (t ↔ d≤16)

theorem border (d : Nat) (t : Prop) (x : restriction «rabbi-yehudah-b-ilai» d t) : (t ∧ ¬(d<16) ↔ d=16) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabban-yochanan-b-zakkai» := by decide
  unfold restriction at *
  grind

theorem agreement (d : Nat) (t u : Prop) (x : restriction «rabbi-yehudah-b-ilai» d t) (y : restriction «rabban-yochanan-b-zakkai» d u) : (u ↔ t) ∧ (¬u → 16<d) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabban-yochanan-b-zakkai» := by decide
  unfold restriction at *
  grind

end Talmud.InclusiveOmerDay
