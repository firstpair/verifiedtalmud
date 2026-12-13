import VerifiedTalmud.Catalog

namespace Talmud.MutualService
open Catalog
set_option autoImplicit false

def joint (p : Person) (a j d t : Prop) := p=«yoav» ∧ (a → j) ∨ p=«king-david» ∧ (t → d)

theorem both (a j d t : Prop) (x : joint «yoav» a j d t) (y : joint «king-david» a j d t) (z : a ∧ t) : j ∧ d := by
  have distinct : «yoav» ≠ «king-david» := by decide
  unfold joint at *
  grind

theorem limits (a j d t : Prop) (x : joint «yoav» a j d t) (y : joint «king-david» a j d t) (z : ¬j ∨ ¬d) (w : a ∨ t) : (a ↔ ¬d) ∧ (t ↔ ¬j) := by
  have distinct : «yoav» ≠ «king-david» := by decide
  unfold joint at *
  grind

end Talmud.MutualService
