import VerifiedTalmud.Catalog

namespace Talmud.VesselMajorityUniqueness
open Catalog
set_option autoImplicit false

def part (p : Person) (a b : Nat) := p=«rav-pappa» ∧ (a+b<2*a)

theorem exclusive (a b : Nat) (h : part «rav-pappa» a b) : ¬part «rav-pappa» b a ∧ b<a := by
  unfold part at *
  grind

theorem equal (a b : Nat) : (¬part «rav-pappa» a b ∧ ¬part «rav-pappa» b a ↔ a=b) ∧ (a=b → a+b≤2*a ∧ a+b≤2*b) := by
  unfold part at *
  grind

end Talmud.VesselMajorityUniqueness
