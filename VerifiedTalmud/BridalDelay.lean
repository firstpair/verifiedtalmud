import VerifiedTalmud.Catalog

namespace Talmud.BridalDelay
open Catalog
set_option autoImplicit false

def challenge (p : Person) (b a f : Prop) := p=«yochanan-ben-bag-bag» ∧ ((b → a) ∧ (f → ¬a))

theorem counter (b a f : Prop) (x : challenge «yochanan-ben-bag-bag» b a f) (h : f) : ¬b ∧ ¬a := by
  unfold challenge at *
  grind

theorem limit (b f : Prop) : (challenge «yochanan-ben-bag-bag» b True f ∨ challenge «yochanan-ben-bag-bag» b False f) ↔ ¬(b ∧ f) := by
  unfold challenge at *
  grind

end Talmud.BridalDelay
