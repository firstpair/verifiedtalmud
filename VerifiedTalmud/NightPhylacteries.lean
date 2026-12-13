import VerifiedTalmud.Catalog

namespace Talmud.NightPhylacteries
open Catalog
set_option autoImplicit false

def observation (p : Person) (n c v : Prop) := p=«rabbi-abahu» ∧ ((n → v) ∧ (c → ¬n))

theorem continuation (n c v : Prop) (h : observation «rabbi-abahu» n c v) (x : ¬v) : ¬n ∧ observation «rabbi-abahu» n True v := by
  unfold observation at *
  grind

theorem alternatives : observation «rabbi-abahu» False True False ∧ observation «rabbi-abahu» False False False ∧ ¬observation «rabbi-abahu» True False False := by
  unfold observation at *
  grind

end Talmud.NightPhylacteries
