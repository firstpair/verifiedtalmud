import VerifiedTalmud.Catalog

namespace Talmud.SeasonalPit
open Catalog
set_option autoImplicit false

def volume (p : Person) (rain : Bool) (a b : Nat) := if p=«rav-nachman-b-yaakov» then (if rain then a+2*b else 2*b) else 0

theorem difference (a b : Nat) : volume «rav-nachman-b-yaakov» true a b - volume «rav-nachman-b-yaakov» false a b=a := by
  unfold volume at *
  grind

theorem recover (a b x y : Nat) (h : volume «rav-nachman-b-yaakov» true a b=volume «rav-nachman-b-yaakov» true x y) (k : volume «rav-nachman-b-yaakov» false a b=volume «rav-nachman-b-yaakov» false x y) : a=x ∧ b=y := by
  unfold volume at *
  grind

end Talmud.SeasonalPit
