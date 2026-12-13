import VerifiedTalmud.Catalog

namespace Talmud.GriefException
open Catalog
set_option autoImplicit false

def exempt (p : Person) (d a : Prop) := p=«rav» ∧ (d ∧ a)

theorem mourner (d a : Prop) : (d ∧ ¬exempt «rav» d a) ↔ d ∧ ¬a := by
  unfold exempt at *
  grind

theorem separate (d a : Prop) (h : exempt «rav» d a) (x : Prop) (b : ¬exempt «rav» d x) : a ∧ ¬x ∧ d := by
  unfold exempt at *
  grind

end Talmud.GriefException
