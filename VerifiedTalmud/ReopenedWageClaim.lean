import VerifiedTalmud.Catalog

namespace Talmud.ReopenedWageClaim
open Catalog
set_option autoImplicit false

def relief (p : Person) (f w m : Prop) := p=«rabbi-yose-b-yehudah» ∧ ((f ∧ ¬w ∧ ¬m) ∨ (¬f ∧ ¬w ∧ m))

theorem reconstruct (f w m : Prop) (h : relief «rabbi-yose-b-yehudah» f w m) : (f ↔ ¬m) ∧ ¬w := by
  unfold relief at *
  grind

theorem comparison (f w m : Prop) (h : relief «rabbi-yose-b-yehudah» f w m) (z : Prop) (k : z ↔ w ∨ m) : (z ↔ ¬f) ∧ ¬(w ∧ m) := by
  unfold relief at *
  grind

end Talmud.ReopenedWageClaim
