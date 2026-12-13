import VerifiedTalmud.Catalog

namespace Talmud.PendingCrown
open Catalog
set_option autoImplicit false

def argument (p : Person) (t f : Prop) := p=«abigail» ∧ (f ∧ ¬t)

theorem timing (t f : Prop) (h : argument «abigail» t f) : ¬(f → t) ∧ ¬(f ↔ t) := by
  unfold argument at *
  grind

theorem application (t f j : Prop) (h : argument «abigail» t f) (x : j → t) : f ∧ ¬j := by
  unfold argument at *
  grind

end Talmud.PendingCrown
