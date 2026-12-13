import VerifiedTalmud.Catalog

namespace Talmud.FixedOverride
open Catalog
set_option autoImplicit false

def overrideTest (f t s : Prop) := ((t ↔ f) ∧ (s ↔ f))

theorem same (f t s : Prop) (h : overrideTest f t s) : (s ↔ t) ∧ (¬t → ¬f) := by
  unfold overrideTest at *
  grind

theorem mismatch (f c : Prop) : (overrideTest f c c ↔ (f ↔ c)) ∧ (¬ overrideTest f True True ↔ ¬f) := by
  unfold overrideTest at *
  grind

end Talmud.FixedOverride
