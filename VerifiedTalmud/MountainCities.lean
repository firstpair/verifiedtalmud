import VerifiedTalmud.Catalog

namespace Talmud.MountainCities
open Catalog
set_option autoImplicit false

def population (p : Person) (e t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ t=(600000-3)*e+3*(e+e)

theorem extras (e t : Nat) (h : population «rabbi-yochanan-b-napacha» e t) : t=600003*e ∧ t-600000*e=3*e := by
  unfold population at *
  grind

theorem inverse (e t f u : Nat) (x : population «rabbi-yochanan-b-napacha» e t) (y : population «rabbi-yochanan-b-napacha» f u) : (t=u ↔ e=f) ∧ (t<u ↔ e<f) := by
  unfold population at *
  grind

end Talmud.MountainCities
