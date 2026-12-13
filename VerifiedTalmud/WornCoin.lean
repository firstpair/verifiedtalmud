import VerifiedTalmud.Catalog

namespace Talmud.WornCoin
open Catalog
set_option autoImplicit false

/- Use pundion units for the two positions expressed in those units. -/
def tolerated (p : Person) (loss : Nat) :=
  (p = «rabbi-yehudah-b-ilai» ∧ loss ≤ 4) ∨ (p = «shimon-bar-yochai» ∧ loss ≤ 8)

theorem disagreement (d : Nat) :
    (tolerated «shimon-bar-yochai» d ∧ ¬tolerated «rabbi-yehudah-b-ilai» d) ↔
    5 ≤ d ∧ d ≤ 8 := by
  have h : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  simp [tolerated,h,Ne.symm h]
  omega

theorem added_wear (k : Nat) :
    (∀ d, tolerated «rabbi-yehudah-b-ilai» d → tolerated «shimon-bar-yochai» (d+k))
    ↔ k ≤ 4 := by
  have h : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  simp [tolerated,h,Ne.symm h]
  constructor
  · intro h
    have := h 4 (by decide)
    omega
  · intro h d hd
    omega

end Talmud.WornCoin
