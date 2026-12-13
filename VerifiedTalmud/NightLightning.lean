import VerifiedTalmud.Catalog

namespace Talmud.NightLightning
open Catalog
set_option autoImplicit false

def concern (p : Person) (n l c : Prop) := p=«rava» ∧ (n ∧ (l ∨ c))

theorem night (n l c : Prop) (x : concern «rava» n l c) (y : ¬l) : n ∧ c := by
  unfold concern at *
  grind

theorem addition (n l c : Prop) : (concern «rava» n True c ∧ ¬concern «rava» n l c) ↔ n ∧ ¬l ∧ ¬c := by
  unfold concern at *
  grind

end Talmud.NightLightning
