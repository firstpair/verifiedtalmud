import VerifiedTalmud.Catalog

namespace Talmud.ChildAppearance
open Catalog
set_option autoImplicit false

def due (s w r : Prop) := (¬s ∨ (r ∧ w))

theorem distinguish (r w : Prop) : (due False w r ∧ ¬ due True w r) ↔ ¬r ∨ ¬w := by
  unfold due at *
  grind

theorem schools (r w : Prop) (h : w → r) : (due True w r ↔ w) ∧ ((r ∧ ¬ due True w r) ↔ r ∧ ¬w) := by
  unfold due at *
  grind

end Talmud.ChildAppearance
