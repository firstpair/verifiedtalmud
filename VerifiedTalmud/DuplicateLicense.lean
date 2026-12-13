import VerifiedTalmud.Catalog

namespace Talmud.DuplicateLicense
open Catalog
set_option autoImplicit false

def reading (p : Person) (i a b : Prop) := p=«rav-ashi» ∧ ((i ∨ a) ∧ ¬(i ∧ a) ∧ b ∧ ¬(a ∧ b))

theorem first (i a b : Prop) (x : reading «rav-ashi» i a b) : i ∧ ¬a := by
  unfold reading at *
  grind

theorem loss (i a : Prop) (h : a) : ¬reading «rav-ashi» i a True ∧ ¬reading «rav-ashi» i a False := by
  unfold reading at *
  grind

end Talmud.DuplicateLicense
