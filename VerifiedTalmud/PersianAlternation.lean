import VerifiedTalmud.Catalog

namespace Talmud.PersianAlternation
open Catalog
set_option autoImplicit false

def compact (p : Person) (k m : Prop) := p=«rava» ∧ ((k → ¬m) ∧ (¬k → m))

theorem reverse (k m : Prop) (x : compact «rava» k m) : compact «rava» m k ∧ ¬(k ↔ m) := by
  unfold compact at *
  grind

theorem succession (k m n r : Prop) (h : compact «rava» k m) (x : compact «rava» n r) : (k ↔ n) ↔ (m ↔ r) := by
  unfold compact at *
  grind

end Talmud.PersianAlternation
