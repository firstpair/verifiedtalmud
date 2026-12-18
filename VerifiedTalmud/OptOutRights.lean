import VerifiedTalmud.RenouncedSupport
import VerifiedTalmud.Catalog

namespace Talmud.OptOutRights
open Catalog
set_option autoImplicit false

def decline (p : Person) (b r : Prop) := p=«rava» ∧ b ∧ r

theorem exchange (b r : Prop) (s e x y : Nat) (w : decline «rava» b r) (a : RenouncedSupport.package «rav» True s e x) (c : RenouncedSupport.package «rav» False s e y) : b ∧ r ∧ (y<x ↔ s<e) := by
  have h := RenouncedSupport.prefer s e x y a c
  exact ⟨w.2.1,w.2.2,h.2.1⟩

theorem independent (b r : Prop) (s e z : Nat) (a : decline «rava» b r) (c : RenouncedSupport.package «rav» True s e z) (d : s≠e) : ¬RenouncedSupport.package «rav» False s e z ∧ b ∧ r := by
  exact ⟨fun h => d ((RenouncedSupport.neutral True s e z c).2.mp (by simpa using h)).symm, a.2.1, a.2.2⟩

end Talmud.OptOutRights
