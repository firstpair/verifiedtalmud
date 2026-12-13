import VerifiedTalmud.Catalog

namespace Talmud.SelfExclusion
open Catalog
set_option autoImplicit false

def step (p : Person) (b i r a : Prop) := p=«rav» ∧ ((r → b ∨ i) ∧ (a ↔ (b ∨ i) ∧ ¬r))

theorem cancel (b i : Prop) (x : b ∨ i) : step «rav» b i True False ∧ ¬step «rav» b i True True := by
  unfold step at *
  grind

theorem inferRelease (b i r a : Prop) (x : step «rav» b i r a) : (r ↔ (b ∨ i) ∧ ¬a) ∧ (¬b ∧ ¬i → ¬a ∧ ¬r) := by
  unfold step at *
  grind

end Talmud.SelfExclusion
