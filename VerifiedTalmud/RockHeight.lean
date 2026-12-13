import VerifiedTalmud.Catalog

namespace Talmud.RockHeight
open Catalog
set_option autoImplicit false

def unity (p : Person) (h : Nat) (s : Prop) := p=«hanina-son-of-rabbi-hillel» ∧ (h<10 ∧ s)

theorem bound (h k : Nat) (s : Prop) (x : unity «hanina-son-of-rabbi-hillel» h s) : (¬unity «hanina-son-of-rabbi-hillel» (h+k) s ↔ 10-h≤k) := by
  unfold unity at *
  grind

theorem adjacency (h : Nat) : (unity «hanina-son-of-rabbi-hillel» h True ∧ ¬unity «hanina-son-of-rabbi-hillel» h False) ↔ h≤9 := by
  unfold unity at *
  grind

end Talmud.RockHeight
