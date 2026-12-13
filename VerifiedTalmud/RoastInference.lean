import VerifiedTalmud.Catalog

namespace Talmud.RoastInference
open Catalog
set_option autoImplicit false

def scope (p : Person) (a z f : Prop) := p=«rav-chisda» ∧ (a ↔ (z ∧ f))

theorem infer (z f : Prop) (x : scope «rav-chisda» True z f) : ¬(z → ¬f) ∧ ¬scope «rav-chisda» True z False := by
  unfold scope at *
  grind

theorem independent (z f : Prop) (x : scope «rav-chisda» False z f) (h : z) : ¬f ∧ scope «rav-chisda» True z True := by
  unfold scope at *
  grind

end Talmud.RoastInference
