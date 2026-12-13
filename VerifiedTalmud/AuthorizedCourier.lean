import VerifiedTalmud.Catalog

namespace Talmud.AuthorizedCourier
open Catalog
set_option autoImplicit false

def liable (b p a : Prop) := b ∨ p ∧ a

theorem assent (b p : Prop) : liable b p True ∧ ¬liable b p False ↔ ¬b ∧ p := by
  unfold liable at *
  grind

theorem unrequested (b p a : Prop) (h : ¬liable b p a) : ¬b ∧ (p → ¬a) := by
  unfold liable at *
  grind

end Talmud.AuthorizedCourier
