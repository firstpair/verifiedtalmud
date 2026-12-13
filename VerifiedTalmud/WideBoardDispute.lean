import VerifiedTalmud.Catalog

namespace Talmud.WideBoardDispute
open Catalog
set_option autoImplicit false

def dispute (p : Person) (w : Nat) (d : Prop) := p=«rav» ∧ (d ↔ 4≤w) ∨ p=«shmuel-(amora)» ∧ (d ↔ w<4)

theorem inverse (w : Nat) (d : Prop) (x : dispute «rav» w d) : ¬dispute «shmuel-(amora)» w d ∧ (dispute «shmuel-(amora)» w (¬d)) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold dispute at *
  grind

theorem crossing (w k : Nat) (x : dispute «shmuel-(amora)» w True) : (dispute «rav» (w+k) True ↔ 4-w≤k) ∧ dispute «rav» w False := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold dispute at *
  grind

end Talmud.WideBoardDispute
