import VerifiedTalmud.Catalog

namespace Talmud.WineCustody
open Catalog
set_option autoImplicit false

def covered (p : Person) (b r k s : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (b ∨ r) ∧ (k ∨ s)

theorem key (b r k s : Prop) (x : covered «rabbi-eliezer-b-hyrcanus» b r k s) : covered «rabbi-eliezer-b-hyrcanus» b r False s ↔ s := by
  unfold covered at *
  grind

theorem exchange (b r k s : Prop) (x : covered «rabbi-eliezer-b-hyrcanus» b r k s) : covered «rabbi-eliezer-b-hyrcanus» r b s k ∧ (covered «rabbi-eliezer-b-hyrcanus» b False k False ↔ b ∧ k) := by
  unfold covered at *
  grind

end Talmud.WineCustody
