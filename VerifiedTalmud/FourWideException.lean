import VerifiedTalmud.Catalog

namespace Talmud.FourWideException
open Catalog
set_option autoImplicit false

def teaching (p : Person) (w f s a : Prop) := p=«rav» ∧ ((f → w) ∧ (a ↔ (w ∧ s) ∨ f))

theorem reconcile (w f s a : Prop) (h : teaching «rav» w f s a) : (a → w) ∧ ((a ∧ ¬s) ↔ f ∧ ¬s) := by
  unfold teaching at *
  grind

theorem gap (w f s a : Prop) (h : teaching «rav» w f s a) : (w ∧ ¬a ↔ w ∧ ¬f ∧ ¬s) := by
  unfold teaching at *
  grind

end Talmud.FourWideException
