import VerifiedTalmud.Catalog

namespace Talmud.RecognizableDilution
open Catalog
set_option autoImplicit false

def limitRule (p : Person) (v a b s : Prop) := p=«rava» ∧ ((v → ¬a) ∧ (b → a ∨ s))

theorem ground (v a b s : Prop) (h : limitRule «rava» v a b s) (k : v) (l : b) : s ∧ ¬a := by
  unfold limitRule at *
  grind

theorem reply (v a b s : Prop) (h : limitRule «rava» v a b s) (k : ¬s) : (v → ¬b) ∧ (b → ¬v) := by
  unfold limitRule at *
  grind

end Talmud.RecognizableDilution
