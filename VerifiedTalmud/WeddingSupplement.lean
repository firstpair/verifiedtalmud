import VerifiedTalmud.Catalog

namespace Talmud.WeddingSupplement
open Catalog
set_option autoImplicit false

def amount (p : Person) (married : Bool) (base extra : Nat) :=
  if married = true ∨ p ≠ «rabbi-elazar-b-azaryah» then base + extra else base

theorem gap (b e : Nat) (m : Bool) :
    amount «rabbi-elazar-b-azaryah» m b e < b + e ↔ m = false ∧ 0 < e := by
  cases m <;> simp [amount]

theorem offset (e : Nat) :
    amount «rabbi-elazar-b-azaryah» false 200 e =
    amount «rabbi-elazar-b-azaryah» true 100 e ↔ e = 100 := by
  simp [amount]
  omega

end Talmud.WeddingSupplement
