import VerifiedTalmud.Catalog

namespace Talmud.RefusedPresent
open Catalog
set_option autoImplicit false

def gifts (p : Person) (t e g : Nat) := p=«elisha» ∧ (e=0 ∧ 0<g ∧ e+g≤t)

theorem distinction (t e g : Nat) (x : gifts «elisha» t e g) : e<g ∧ 0<t ∧ ¬gifts «elisha» t g e := by
  unfold gifts at *
  grind

theorem unfixed (t : Nat) (x : t≥2) : gifts «elisha» t 0 1 ∧ gifts «elisha» t 0 t := by
  unfold gifts at *
  grind

end Talmud.RefusedPresent
