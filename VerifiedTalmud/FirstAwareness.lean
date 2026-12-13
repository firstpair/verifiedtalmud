import VerifiedTalmud.Catalog

namespace Talmud.FirstAwareness
open Catalog
set_option autoImplicit false

def awareness (p : Person) (d c w : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((d → w) ∧ (c → d))

theorem stronger (d c w : Prop) (x : awareness «rabbi-yochanan-b-napacha» d c w) (h : c) : w ∧ ¬awareness «rabbi-yochanan-b-napacha» d c False := by
  unfold awareness at *
  grind

theorem limits (d c : Prop) : (awareness «rabbi-yochanan-b-napacha» d c True ∧ awareness «rabbi-yochanan-b-napacha» d c False) ↔ ¬d ∧ ¬c := by
  unfold awareness at *
  grind

end Talmud.FirstAwareness
