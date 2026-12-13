import VerifiedTalmud.Catalog

namespace Talmud.DrippingReceiver
open Catalog
set_option autoImplicit false

def concern (b l r : Prop) := (b ∨ l ∧ r)

theorem receiver (b l r : Prop) : (concern b l r ∧ ¬ concern b l False) ↔ ¬b ∧ l ∧ r := by
  unfold concern at *
  grind

theorem order (l r : Prop) : (concern True l r ↔ concern False l r) ↔ l ∧ r := by
  unfold concern at *
  grind

end Talmud.DrippingReceiver
