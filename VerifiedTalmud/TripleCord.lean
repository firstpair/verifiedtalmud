import VerifiedTalmud.Catalog

namespace Talmud.TripleCord
open Catalog
set_option autoImplicit false

def cord (p : Person) (n : Nat) (r g : Prop) := p=«rav-zera» ∧ ((3≤n ∧ ¬r → g))

theorem failure (n : Nat) (r : Prop) (x : cord «rav-zera» n r False) : (n≥3 → r) ∧ (¬r → n≤2) := by
  unfold cord at *
  grind

theorem threshold (n k : Nat) (h : n<3) : (¬cord «rav-zera» (n+k) False False ↔ 3-n≤k) ∧ cord «rav-zera» (n+k) True False := by
  unfold cord at *
  grind

end Talmud.TripleCord
