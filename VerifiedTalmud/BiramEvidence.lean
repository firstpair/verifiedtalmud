import VerifiedTalmud.Catalog

namespace Talmud.BiramEvidence
open Catalog
set_option autoImplicit false

def marriage (p : Person) (m l : Prop) (b n : Nat) := p=«rav-yosef-b-chiyya» ∧ ((m → l) ∧ (l → b≤n))

theorem evidence (m l : Prop) (b n : Nat) (h : marriage «rav-yosef-b-chiyya» m l b n) (x : m) : b≤n ∧ l := by
  unfold marriage at *
  grind

theorem border (b : Nat) : marriage «rav-yosef-b-chiyya» True True b b ∧ marriage «rav-yosef-b-chiyya» True True b (b+1) := by
  unfold marriage at *
  grind

end Talmud.BiramEvidence
