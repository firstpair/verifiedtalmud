import VerifiedTalmud.Catalog

namespace Talmud.OwnerTiming
open Catalog
set_option autoImplicit false

def disputed (p : Person) (s o : Nat) := p=«rav-yosef-b-chiyya» ∧ s<o

theorem advance (s o k : Nat) (h : disputed «rav-yosef-b-chiyya» s o) : disputed «rav-yosef-b-chiyya» (s+k) o ↔ k<o-s := by
  unfold disputed at *
  grind

theorem earlier (s o : Nat) (a : o<s) : ¬disputed «rav-yosef-b-chiyya» s o ∧ disputed «rav-yosef-b-chiyya» o s := by
  unfold disputed at *
  grind

end Talmud.OwnerTiming
