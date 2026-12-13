import VerifiedTalmud.Catalog

namespace Talmud.WaterDirection
open Catalog
set_option autoImplicit false

def substitute (p : Person) (w c : Prop) := p=«rava» ∧ (¬w ∧ c)

theorem clean (w c : Prop) (h : substitute «rava» w c) : ¬(c → w) ∧ ¬substitute «rava» w (¬c) := by
  unfold substitute at *
  grind

theorem search (w c : Prop) (h : substitute «rava» w c) (a : Prop) (j : a → w) : ¬a ∧ c := by
  unfold substitute at *
  grind

end Talmud.WaterDirection
