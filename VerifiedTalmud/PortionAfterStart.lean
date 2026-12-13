import VerifiedTalmud.Catalog

namespace Talmud.PortionAfterStart
open Catalog
set_option autoImplicit false

def acquire (a b : Prop) := ((a ∨ b) ∧ ¬(a ∧ b))

theorem symmetry (a b : Prop) : (acquire a b ↔ acquire b a) ∧ (acquire a b ↔ (a ↔ ¬b)) := by
  unfold acquire at *
  grind

theorem both (a b : Prop) (x : a ∨ b) : (¬ acquire a b ↔ a ∧ b) ∧ (¬ acquire a b → ¬ acquire True True) := by
  unfold acquire at *
  grind

end Talmud.PortionAfterStart
