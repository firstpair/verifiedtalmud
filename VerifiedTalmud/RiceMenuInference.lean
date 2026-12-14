import VerifiedTalmud.Catalog

namespace Talmud.RiceMenuInference
open Catalog
set_option autoImplicit false

def reading (p : Person) (r c a : Prop) := p=«rav-ashi» ∧ ((r → ¬c) ∧ (a → c))

theorem infer (r c a : Prop) (x : reading «rav-ashi» r c a) (y : r) : ¬c ∧ ¬a := by
  unfold reading at *
  grind

theorem converse : reading «rav-ashi» False False False ∧ reading «rav-ashi» True False False := by
  unfold reading at *
  grind

end Talmud.RiceMenuInference
