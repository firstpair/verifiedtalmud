import VerifiedTalmud.Catalog

namespace Talmud.SacredPigments
open Catalog
set_option autoImplicit false

def rescued (p : Person) (h a : Nat) (d : Prop) := p=«rav-nachman-b-yaakov» ∧ (d ∨ 85≤h+a)

theorem complete (h a : Nat) (x : h<85) : rescued «rav-nachman-b-yaakov» h a False ↔ 85-h≤a := by
  unfold rescued at *
  grind

theorem single (h a : Nat) : (rescued «rav-nachman-b-yaakov» h (a+1) False ∧ ¬rescued «rav-nachman-b-yaakov» h a False) ↔ h+a=84 := by
  unfold rescued at *
  grind

end Talmud.SacredPigments
