import VerifiedTalmud.Catalog

namespace Talmud.MissingSigns
open Catalog
set_option autoImplicit false

def explanation (p : Person) (l b a : Prop) := p=«rava» ∧ ((l ∨ b) ∧ (l → a) ∧ (b → a))

theorem test (l b a : Prop) (x : explanation «rava» l b a) (y : ¬l) : b ∧ a := by
  unfold explanation at *
  grind

theorem ambiguity (a : Prop) (x : a) : explanation «rava» True False a ∧ explanation «rava» False True a := by
  unfold explanation at *
  grind

end Talmud.MissingSigns
