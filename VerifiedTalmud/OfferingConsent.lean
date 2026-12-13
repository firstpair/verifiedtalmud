import VerifiedTalmud.Catalog

namespace Talmud.OfferingConsent
open Catalog
set_option autoImplicit false

def analogy (p : Person) (f d w : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((f ∨ d ∨ w) ∧ ¬f ∧ ¬d)

theorem remaining (f d w : Prop) (h : analogy «rabbi-yochanan-b-napacha» f d w) : w ∧ ¬(f ∨ d) := by
  unfold analogy at *
  grind

theorem limits (f d : Prop) : ¬analogy «rabbi-yochanan-b-napacha» f d False ∧ analogy «rabbi-yochanan-b-napacha» False False True := by
  unfold analogy at *
  grind

end Talmud.OfferingConsent
