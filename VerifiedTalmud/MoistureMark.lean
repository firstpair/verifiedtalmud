import VerifiedTalmud.Catalog

namespace Talmud.MoistureMark
open Catalog
set_option autoImplicit false

def bar (p : Person) (w m : Prop) := p=«shmuel-(amora)» ∧ w ∨ p=«rav» ∧ m

theorem mark (w m : Prop) : (bar «rav» w m ∧ ¬bar «shmuel-(amora)» w m) ↔ m ∧ ¬w := by
  have distinct : «shmuel-(amora)» ≠ «rav» := by decide
  unfold bar at *
  grind

theorem overlap (w m : Prop) (x : w → m) : (bar «rav» w m ∧ bar «shmuel-(amora)» w m) ↔ w := by
  have distinct : «shmuel-(amora)» ≠ «rav» := by decide
  unfold bar at *
  grind

end Talmud.MoistureMark
