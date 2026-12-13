import VerifiedTalmud.Catalog

namespace Talmud.WageRecourse
open Catalog
set_option autoImplicit false

def withinCap (p : Person) (w c e : Nat) := p=«rav-nachman-b-yaakov» ∧ c+e≤w

theorem remaining (w c e : Nat) (h : withinCap «rav-nachman-b-yaakov» w c 0) : withinCap «rav-nachman-b-yaakov» w c e ↔ e≤w-c := by
  unfold withinCap at *
  grind

theorem split (w c e : Nat) (h : withinCap «rav-nachman-b-yaakov» w c e) : withinCap «rav-nachman-b-yaakov» w e c ∧ withinCap «rav-nachman-b-yaakov» w (c+e) 0 := by
  unfold withinCap at *
  grind

end Talmud.WageRecourse
