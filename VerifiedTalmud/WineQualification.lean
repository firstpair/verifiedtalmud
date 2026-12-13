import VerifiedTalmud.Catalog

namespace Talmud.WineQualification
open Catalog
set_option autoImplicit false

def scopeTest (p : Person) (n q : Nat) := p=«rav-nachman-b-yaakov» ∧ (0<n ∧ n≤q)

theorem excess (n q d : Nat) (h : scopeTest «rav-nachman-b-yaakov» n q) : ¬scopeTest «rav-nachman-b-yaakov» (n+d) q ↔ q-n<d := by
  unfold scopeTest at *
  grind

theorem joint (a b q : Nat) (x : scopeTest «rav-nachman-b-yaakov» a q) (y : scopeTest «rav-nachman-b-yaakov» b q) : (scopeTest «rav-nachman-b-yaakov» (a+b) q ↔ b≤q-a) ∧ a+b≤2*q := by
  unfold scopeTest at *
  grind

end Talmud.WineQualification
