import VerifiedTalmud.Catalog

namespace Talmud.FireAndStudy
open Catalog
set_option autoImplicit false

def analogy (f t b : Prop) := (¬f ∧ (t → f) ∧ (b → t))

theorem speech (f t b : Prop) (x : analogy f t b) : ¬t ∧ ¬b := by
  unfold analogy at *
  grind

theorem limits (f t b : Prop) (a : ¬f) (h : b → t) : (¬analogy f t b ↔ t) ∧ (b → ¬analogy f t b) := by
  unfold analogy at *
  grind

end Talmud.FireAndStudy
