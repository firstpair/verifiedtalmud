import VerifiedTalmud.Catalog

namespace Talmud.IntermediateCategory
open Catalog
set_option autoImplicit false

def intermediate (p : Person) (l d : Prop) := p=«rav-zera» ∧ (¬l ∧ ¬d)

theorem dichotomy (l d : Prop) (x : intermediate «rav-zera» l d) : ¬(¬l → d) ∧ ¬(¬d → l) := by
  unfold intermediate at *
  grind

theorem effects (l d a b : Prop) (h : intermediate «rav-zera» l d) (x : a ↔ l) (y : b ↔ d) : ¬a ∧ ¬b ∧ ¬(a ↔ ¬b) := by
  unfold intermediate at *
  grind

end Talmud.IntermediateCategory
