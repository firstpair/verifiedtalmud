import VerifiedTalmud.Catalog

namespace Talmud.TrappingCases
open Catalog
set_option autoImplicit false

def liability (e p n : Prop) := ((e ∨ ¬p ∧ n))

theorem purpose (e p : Prop) : (liability e p True ∧ ¬liability e p False) ↔ ¬e ∧ ¬p := by
  unfold liability at *
  grind

theorem distinct (e p n : Prop) (h : ¬(e ∧ p)) : (¬(liability e p n ↔ e ∨ p)) ↔ p ∨ (¬e ∧ n) := by
  unfold liability at *
  grind

end Talmud.TrappingCases
