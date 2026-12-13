import VerifiedTalmud.Catalog

namespace Talmud.PreventionException
open Catalog
set_option autoImplicit false

def override (p : Person) (t r d : Prop) := p=«rava» ∧ ((t ∧ ¬r → ¬d) ∧ (r → d))

theorem presence (t r d : Prop) (a : override «rava» t r d) (h : t) : d ↔ r := by
  unfold override at *
  grind

theorem intervention (t r d : Prop) (a : override «rava» t r d) (x : ¬d) : ¬r ∧ ¬(t ∧ r) := by
  unfold override at *
  grind

end Talmud.PreventionException
