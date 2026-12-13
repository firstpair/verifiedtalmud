import VerifiedTalmud.Catalog

namespace Talmud.MaternalEffect
open Catalog
set_option autoImplicit false

def covered (p : Person) (m f : Prop) (y : Nat) := p=«rabbi-shimon-shezuri» ∧ (m ∧ f ∧ y≤5)

theorem continuity (m f : Prop) (y : Nat) (x : covered «rabbi-shimon-shezuri» m f y) : covered «rabbi-shimon-shezuri» m f 5 ∧ ¬covered «rabbi-shimon-shezuri» (¬m) f y := by
  unfold covered at *
  grind

theorem contrast (m f : Prop) (y : Nat) (x : y≤5) : (¬covered «rabbi-shimon-shezuri» m f y ∧ f) ↔ f ∧ ¬m := by
  unfold covered at *
  grind

end Talmud.MaternalEffect
