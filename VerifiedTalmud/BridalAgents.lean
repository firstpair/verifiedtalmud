import VerifiedTalmud.Catalog

namespace Talmud.BridalAgents
open Catalog
set_option autoImplicit false

def constraint (p : Person) (h c : Prop) := p=«rav-zera» ∧ h → c

theorem outside (h c : Prop) (x : constraint «rav-zera» h c) (a : ¬c) : ¬h ∧ ¬constraint «rav-zera» True c := by
  unfold constraint at *
  grind

theorem inside (c : Prop) : constraint «rav-zera» True c ∧ constraint «rav-zera» False c ↔ c := by
  unfold constraint at *
  grind

end Talmud.BridalAgents
