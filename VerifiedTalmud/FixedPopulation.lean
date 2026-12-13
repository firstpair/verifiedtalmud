import VerifiedTalmud.Catalog

namespace Talmud.FixedPopulation
open Catalog
set_option autoImplicit false

def majority (p : Person) (a b : Nat) (f : Prop) := p=«rabbi-yannai» ∧ (b<a ∧ (f → b=0))

theorem fixed (a b : Nat) : (majority «rabbi-yannai» a b False ∧ ¬majority «rabbi-yannai» a b True) ↔ 0<b ∧ b<a := by
  unfold majority at *
  grind

theorem growth (k : Nat) : majority «rabbi-yannai» (9+k) 1 False ∧ ¬majority «rabbi-yannai» (9+k) 1 True := by
  unfold majority at *
  grind

end Talmud.FixedPopulation
