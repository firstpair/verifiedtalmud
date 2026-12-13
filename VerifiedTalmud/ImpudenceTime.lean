import VerifiedTalmud.Catalog

namespace Talmud.ImpudenceTime
open Catalog
set_option autoImplicit false

def timing (p : Person) (i a z : Prop) := p=«rav-nachman-b-yaakov» ∧ ((i → a) ∧ (i → z))

theorem both (i a f : Prop) (h : timing «rav-nachman-b-yaakov» i a f) (x : i) : a ∧ f := by
  unfold timing at *
  grind

theorem independence (a f : Prop) : (timing «rav-nachman-b-yaakov» True a f ↔ a) ↔ (a → f) := by
  unfold timing at *
  grind

end Talmud.ImpudenceTime
