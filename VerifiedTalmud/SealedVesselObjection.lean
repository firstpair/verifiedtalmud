import VerifiedTalmud.Catalog

namespace Talmud.SealedVesselObjection
open Catalog
set_option autoImplicit false

def inference (p : Person) (t z i : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((t ∧ z → i) ∧ ¬i)

theorem exclude (t z i : Prop) (h : inference «rabbi-yochanan-b-napacha» t z i) (a : t) : ¬z := by
  unfold inference at *
  grind

theorem reply : inference «rabbi-yochanan-b-napacha» False True False ∧ inference «rabbi-yochanan-b-napacha» False False False := by
  unfold inference at *
  grind

end Talmud.SealedVesselObjection
