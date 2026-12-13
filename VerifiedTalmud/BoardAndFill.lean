import VerifiedTalmud.Catalog

namespace Talmud.BoardAndFill
open Catalog
set_option autoImplicit false

def options (f : Prop) (w : Nat) (j s : Prop) := ((j ↔ f ∨ 4≤w) ∧ (s ↔ ¬f))

theorem both (f : Prop) (w : Nat) (j s : Prop) (h : options f w j s) : (j ∧ s) ↔ ¬f ∧ 4≤w := by
  unfold options at *
  grind

theorem diagnose (f : Prop) (w : Nat) (j s : Prop) (x : options f w j s) : (¬j ↔ s ∧ w<4) ∧ (¬s → j) := by
  unfold options at *
  grind

end Talmud.BoardAndFill
