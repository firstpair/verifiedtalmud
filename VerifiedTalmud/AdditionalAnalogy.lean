import VerifiedTalmud.Catalog

namespace Talmud.AdditionalAnalogy
open Catalog
set_option autoImplicit false

def extensionTest (p : Person) (h d i : Prop) := p=«rabbi-elazar-b-shimon» ∧ ((h → d) ∧ (d → i))

theorem implication (h d i : Prop) (x : extensionTest «rabbi-elazar-b-shimon» h d i) (y : h) : i ∧ ¬(h → ¬i) := by
  unfold extensionTest at *
  grind

theorem cost (h d i : Prop) (x : extensionTest «rabbi-elazar-b-shimon» h d i) (y : ¬i) : ¬d ∧ ¬h := by
  unfold extensionTest at *
  grind

end Talmud.AdditionalAnalogy
