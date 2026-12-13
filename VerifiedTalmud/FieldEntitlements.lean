import VerifiedTalmud.Catalog

namespace Talmud.FieldEntitlements
open Catalog
set_option autoImplicit false

def gifts (p : Person) (v g t : Nat) := p=«rav-pappa» ∧ (v=4 ∧ g=3 ∧ t=2)

theorem common (v g t : Nat) (x : gifts «rav-pappa» v g t) : v-t=2 ∧ g-t=1 ∧ v+g+t=3*t+3 := by
  unfold gifts at *
  grind

theorem distinctCount (v g t : Nat) (x : gifts «rav-pappa» v g t) : v+g+t-2*t=5 ∧ v+t=2*g := by
  unfold gifts at *
  grind

end Talmud.FieldEntitlements
