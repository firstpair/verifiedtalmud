import VerifiedTalmud.Catalog

namespace Talmud.PeddlerStops
open Catalog
set_option autoImplicit false

def mayEat (p : Person) (first current : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ current < first

theorem interval (first stop i : Nat) :
    (i < stop ∧ ¬mayEat «rabbi-yehudah-b-ilai» first i) ↔
    first ≤ i ∧ i < stop := by simp [mayEat,and_comm]

theorem agreement (first stop : Nat) :
    (∀ i, mayEat «rabbi-yehudah-b-ilai» first i ↔ i < stop) ↔ first = stop := by
  simp [mayEat]
  constructor
  · intro h
    have a := h first
    have b := h stop
    omega
  · rintro rfl i
    rfl

end Talmud.PeddlerStops
