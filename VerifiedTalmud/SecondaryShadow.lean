import VerifiedTalmud.Catalog

namespace Talmud.SecondaryShadow
open Catalog

/- SOURCE: Avodah Zarah 48b:2–3.
MODELING: Use the English geometric explanation of Yohanan’s secondary shade. Measure distance along actual shade. Sitting in primary shade does not establish impurity. -/

def secondary (p : Person) (distance : Nat) (height : Nat) (endShade : Nat) := p=«rabbi-yochanan-b-napacha» ∧ height<distance ∧ distance≤endShade

theorem firstAddedPosition (height : Nat) (endShade : Nat) : secondary «rabbi-yochanan-b-napacha» (height+1) height endShade ↔ height<endShade := by
  unfold secondary at *
  grind

theorem recoverExtension (distance : Nat) (height : Nat) (endShade : Nat) : secondary «rabbi-yochanan-b-napacha» distance height endShade → 0<distance-height ∧ distance-height≤endShade-height := by
  unfold secondary at *
  grind

end Talmud.SecondaryShadow
