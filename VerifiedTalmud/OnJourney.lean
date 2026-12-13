import VerifiedTalmud.Catalog

namespace Talmud.OnJourney
open Catalog
set_option autoImplicit false

def slippers (p : Person) (c l f : Prop) := p=«rav-chisda» ∧ ((c ↔ ¬l) ∧ (f ↔ c))

theorem material (c l f : Prop) (x : slippers «rav-chisda» c l f) : (f ↔ ¬l) ∧ (¬f → l) := by
  unfold slippers at *
  grind

theorem reconcile (c l f : Prop) (u v : Prop) (x : slippers «rav-chisda» c l f) (y : slippers «rav-chisda» u v (¬f)) : (c ↔ v) ∧ (u ↔ l) := by
  unfold slippers at *
  grind

end Talmud.OnJourney
