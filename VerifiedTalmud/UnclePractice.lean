import VerifiedTalmud.Catalog

namespace Talmud.UnclePractice
open Catalog
set_option autoImplicit false

def linen (p : Person) (o a : Prop) := p=«rav» ∧ (o ∧ ¬a)

theorem precedent (o a : Prop) (h : linen «rav» o a) : ¬(o → a) ∧ ¬(¬a → ¬o) := by
  unfold linen at *
  grind

theorem rule (o a r : Prop) (h : linen «rav» o a) (x : o ∧ r → a) : ¬r := by
  unfold linen at *
  grind

end Talmud.UnclePractice
