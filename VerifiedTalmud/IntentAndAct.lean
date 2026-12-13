import VerifiedTalmud.Catalog

namespace Talmud.IntentAndAct
open Catalog
set_option autoImplicit false

def reading (p : Person) (d a i r : Prop) := p=«king-david» ∧ (d ∧ (a → ¬d) ∧ (r → a ∨ i))

theorem intention (d a i : Prop) (h : reading «king-david» d a i True) : i ∧ ¬a := by
  unfold reading at *
  grind

theorem necessity (i r : Prop) : reading «king-david» True False i r ↔ (r → i) := by
  unfold reading at *
  grind

end Talmud.IntentAndAct
