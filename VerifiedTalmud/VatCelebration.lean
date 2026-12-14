import VerifiedTalmud.Catalog

namespace Talmud.VatCelebration
open Catalog
set_option autoImplicit false

def analysis (p : Person) (a f c : Prop) := p=«rav-pappa» ∧ ((a → f) ∧ (f → ¬c))

theorem restriction (a f c : Prop) (x : analysis «rav-pappa» a f c) (h : c) : ¬a ∧ ¬f := by
  unfold analysis at *
  grind

theorem necessity (a c : Prop) : (analysis «rav-pappa» a False c ∨ analysis «rav-pappa» a True c) ↔ ¬(a ∧ c) := by
  unfold analysis at *
  grind

end Talmud.VatCelebration
