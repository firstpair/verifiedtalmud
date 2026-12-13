import VerifiedTalmud.Catalog

namespace Talmud.ReturnShare
open Catalog
set_option autoImplicit false

def partition (p : Person) (t b : Prop) := p=«rav-chisda» ∧ t ∧ ¬b

theorem separation (t b : Prop) (x : partition «rav-chisda» t b) : ¬(t → b) ∧ ¬(t ↔ b) := by
  unfold partition at *
  grind

theorem application (t b : Prop) (h : partition «rav-chisda» t b) : (t ∨ b) ∧ ¬partition «rav-chisda» b t ∧ ¬(t ∧ b) := by
  unfold partition at *
  grind

end Talmud.ReturnShare
