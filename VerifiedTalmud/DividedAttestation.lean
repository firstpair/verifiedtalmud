import VerifiedTalmud.Catalog

namespace Talmud.DividedAttestation
open Catalog
set_option autoImplicit false

def attest (p : Person) (w s : Nat) (v : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (1≤w ∧ 1≤s ∧ w+s≤3 ∧ (v ↔ 3≤w+s))

theorem allocation (w s : Nat) (x : attest «rabbi-yehudah-b-ilai» w s True) : (w=2 ∧ s=1) ∨ (w=1 ∧ s=2) := by
  unfold attest at *
  grind

theorem shared (w s : Nat) (x : attest «rabbi-yehudah-b-ilai» w s True) (q : s<2) : w=2 ∧ s=1 ∧ attest «rabbi-yehudah-b-ilai» s w True := by
  unfold attest at *
  grind

end Talmud.DividedAttestation
