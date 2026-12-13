import VerifiedTalmud.Catalog

namespace Talmud.WarmingVolume
open Catalog
set_option autoImplicit false

def measure (p : Person) (q h : Nat) (a : Prop) := p=«rav» ∧ ((a ↔ q<h))

theorem cross (q h k : Nat) (x : measure «rav» q h True) : (measure «rav» (q+k) h False ↔ h-q≤k) ∧ 0<h-q := by
  unfold measure at *
  grind

theorem same (q h k : Nat) (a : Prop) (x : measure «rav» q h a) : measure «rav» (q+k) (h+k) a ∧ (a → q≠h) := by
  unfold measure at *
  grind

end Talmud.WarmingVolume
