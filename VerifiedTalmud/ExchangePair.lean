import VerifiedTalmud.Catalog

namespace Talmud.ExchangePair
open Catalog
set_option autoImplicit false

def complete (p : Person) (c l : Prop) := p=«rava» ∧ (c ∧ l)

theorem shortfall (c l : Prop) (h : c) : ¬complete «rava» c l ↔ ¬l := by
  unfold complete at *
  grind

theorem both (c l : Prop) : (complete «rava» c l ↔ complete «rava» l c) ∧ ¬(complete «rava» c l ∧ complete «rava» (¬c) l) := by
  unfold complete at *
  grind

end Talmud.ExchangePair
