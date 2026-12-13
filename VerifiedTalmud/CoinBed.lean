import VerifiedTalmud.Catalog

namespace Talmud.CoinBed
open Catalog
set_option autoImplicit false

def blocked (p : Person) (d h n t : Prop) := p=«rav» ∧ d ∧ h ∨ ¬d ∧ (n ∨ t)

theorem overlap (h n t : Prop) : blocked «rav» True h n t ∧ ¬blocked «rav» False h n t ↔ h ∧ ¬n ∧ ¬t := by
  unfold blocked at *
  grind

theorem twilight (h : Prop) (a : h) : blocked «rav» True h False True ∧ blocked «rav» False h False True ∧ ¬blocked «rav» False h False False := by
  unfold blocked at *
  grind

end Talmud.CoinBed
