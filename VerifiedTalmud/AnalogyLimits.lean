import VerifiedTalmud.Catalog

namespace Talmud.AnalogyLimits
open Catalog
set_option autoImplicit false

def inference (p : Person) (i b e : Prop) := p=«rabbi-yishmael-b-elisha» ∧ ((i → b) ∧ (e → ¬i))

theorem separation (i b e : Prop) (h : inference «rabbi-yishmael-b-elisha» i b e) (x : i) : b ∧ ¬e ∧ ¬(b → e) := by
  unfold inference at *
  grind

theorem scope (b e : Prop) : (inference «rabbi-yishmael-b-elisha» True b e ∨ inference «rabbi-yishmael-b-elisha» False b e) ∧ (inference «rabbi-yishmael-b-elisha» True b e → ¬e) := by
  unfold inference at *
  grind

end Talmud.AnalogyLimits
