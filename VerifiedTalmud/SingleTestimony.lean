import VerifiedTalmud.Catalog

namespace Talmud.SingleTestimony
open Catalog
set_option autoImplicit false

def witness (s w l : Prop) := (s ∧ (w ↔ l))

theorem distinguish (s w l : Prop) (x : witness s w l) : (s ∧ ¬l ↔ ¬w) ∧ (l → s ∧ w) := by
  unfold witness at *
  grind

theorem counter (s w l : Prop) (x : witness s w l) : witness s (¬w) (¬l) ∧ ¬witness s (¬w) l := by
  unfold witness at *
  grind

end Talmud.SingleTestimony
