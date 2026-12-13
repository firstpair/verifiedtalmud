import VerifiedTalmud.Catalog

namespace Talmud.DwarfVines
open Catalog
set_option autoImplicit false

def smallPlot (p : Person) (height hand : Nat) (whole : Prop) :=
  p=«rabbi-yochanan-b-napacha» ∧ height < hand ∧ ¬whole

theorem boundary (h u : Nat) (w : Prop) :
    (smallPlot «rabbi-yochanan-b-napacha» h u w ∧ ¬smallPlot «rabbi-yochanan-b-napacha» (h+1) u w) ↔ ¬w ∧ h+1=u := by
  unfold smallPlot at *
  grind

theorem alternative (h u d : Nat) (w : Prop) (x : smallPlot «rabbi-yochanan-b-napacha» h u False) :
    (¬smallPlot «rabbi-yochanan-b-napacha» (h+d) u w) ↔ w ∨ u-h ≤ d := by
  unfold smallPlot at *
  grind

end Talmud.DwarfVines
