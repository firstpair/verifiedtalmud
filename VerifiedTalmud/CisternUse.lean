import VerifiedTalmud.Catalog

namespace Talmud.CisternUse
open Catalog
set_option autoImplicit false

def objection (p : Person) (n e u : Prop) := p=«rabbi-oshaya» ∧ (n → (¬e → ¬u))

theorem beforeNight (n e u : Prop) (x : objection «rabbi-oshaya» n e u) (h : ¬e) (k : u) : ¬n := by
  unfold objection at *
  grind

theorem reply : objection «rabbi-oshaya» False False True ∧ ¬objection «rabbi-oshaya» True False True := by
  unfold objection at *
  grind

end Talmud.CisternUse
