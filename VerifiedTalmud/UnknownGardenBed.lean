import VerifiedTalmud.Catalog

namespace Talmud.UnknownGardenBed
open Catalog
set_option autoImplicit false

def claim (p : Person) (l h r : Nat) (e : Prop) := p=«rava» ∧ (l≤h ∧ l≤r ∧ r≤h ∧ (l<r → e))

theorem minimum (l h r : Nat) (x : claim «rava» l h r False) : r=l ∧ (r=h ↔ l=h) := by
  unfold claim at *
  grind

theorem excess (l h r : Nat) (x : claim «rava» l h r False) (k : l<h) : r<h ∧ h-r=h-l := by
  unfold claim at *
  grind

end Talmud.UnknownGardenBed
