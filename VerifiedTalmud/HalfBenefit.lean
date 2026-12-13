import VerifiedTalmud.Catalog

namespace Talmud.HalfBenefit
open Catalog
set_option autoImplicit false

def penalty (p : Person) (g c : Nat) := p=«rav-nachman-b-yaakov» ∧ (g=2*c)

theorem difference (g c : Nat) (x : penalty «rav-nachman-b-yaakov» g c) (y : 0<g) : 0<c ∧ c<g ∧ g-c=c := by
  unfold penalty at *
  grind

theorem combine (g c a b : Nat) (x : penalty «rav-nachman-b-yaakov» g c) (y : penalty «rav-nachman-b-yaakov» a b) : penalty «rav-nachman-b-yaakov» (g+a) (c+b) ∧ (g<a ↔ c<b) := by
  unfold penalty at *
  grind

end Talmud.HalfBenefit
