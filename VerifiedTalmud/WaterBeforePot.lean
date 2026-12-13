import VerifiedTalmud.Catalog

namespace Talmud.WaterBeforePot
open Catalog
set_option autoImplicit false

def order (p : Person) (d : Prop) (w v : Nat) := p=«rabbi-elazar-b-pedat» ∧ ((d ∧ w<v) ∨ (¬d ∧ v<w))

theorem dual (w v : Nat) : order «rabbi-elazar-b-pedat» True w v ↔ order «rabbi-elazar-b-pedat» False v w := by
  unfold order at *
  grind

theorem separation (w v : Nat) : (order «rabbi-elazar-b-pedat» True w v ∨ order «rabbi-elazar-b-pedat» False w v) ↔ w≠v := by
  unfold order at *
  grind

end Talmud.WaterBeforePot
