import VerifiedTalmud.Catalog

namespace Talmud.NazirConnective
open Catalog
set_option autoImplicit false

def joinRule (p : Person) (c a : Prop) := (p=«rabbi-yehudah-b-ilai» ∧ (a ↔ c)) ∨ (p=«rabbi-meir» ∧ a)

theorem separation (c a b : Prop) (h : joinRule «rabbi-yehudah-b-ilai» c a) (k : joinRule «rabbi-meir» c b) : (¬a ∧ b) ↔ ¬c := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold joinRule at *
  grind

theorem asymmetry (c a b : Prop) (h : joinRule «rabbi-yehudah-b-ilai» c a) (k : joinRule «rabbi-meir» c b) : (a → b) ∧ ((a ↔ b) ↔ c) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold joinRule at *
  grind

end Talmud.NazirConnective
