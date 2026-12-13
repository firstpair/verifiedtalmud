import VerifiedTalmud.Catalog

namespace Talmud.ExcludedSwine
open Catalog
set_option autoImplicit false

def classify (p : Person) (h s k : Prop) := p=«rav-chisda» ∧ ((k → h) ∧ (s → ¬k) ∧ (h ∧ ¬k → s))

theorem infer (h s k : Prop) (x : classify «rav-chisda» h s k) (y : ¬s) : k ↔ h := by
  unfold classify at *
  grind

theorem exceptional (h s k : Prop) (x : classify «rav-chisda» h s k) (y : h) : ¬k ↔ s := by
  unfold classify at *
  grind

end Talmud.ExcludedSwine
