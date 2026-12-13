import VerifiedTalmud.Catalog

namespace Talmud.RemedyScope
open Catalog
set_option autoImplicit false

def excluded (p : Person) (f a b : Prop) := p=«rabbi-yishmael-b-yose» ∧ ((f ∧ ¬a ∧ b) ∨ (¬f ∧ a ∧ ¬b))

theorem endpoints (f a b : Prop) (x : excluded «rabbi-yishmael-b-yose» f a b) : (a ↔ ¬b) ∧ (f ↔ b) := by
  unfold excluded at *
  grind

theorem insufficient (a b : Prop) : (excluded «rabbi-yishmael-b-yose» True a b ∨ excluded «rabbi-yishmael-b-yose» False a b) ↔ ¬(a ↔ b) := by
  unfold excluded at *
  grind

end Talmud.RemedyScope
