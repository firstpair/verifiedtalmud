import VerifiedTalmud.Catalog

namespace Talmud.YavneSessionPresence
open Catalog
set_option autoImplicit false

def suggestion (p : Person) (t u a b : Prop) := p=«rava» ∧ ((u → t) ∧ (a ↔ t) ∧ (b ↔ u))

theorem difference (t u a b : Prop) (x : suggestion «rava» t u a b) : (b → a) ∧ (a≠b ↔ t ∧ ¬u) := by
  unfold suggestion at *
  grind

theorem evidence (t u a b : Prop) (x : suggestion «rava» t u a b) (h : a ∨ b) : t ∧ (¬b → ¬u) := by
  unfold suggestion at *
  grind

end Talmud.YavneSessionPresence
