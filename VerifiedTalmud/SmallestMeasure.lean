import VerifiedTalmud.Catalog

namespace Talmud.SmallestMeasure
open Catalog
set_option autoImplicit false

def minute (p : Person) (amount : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ 0 < amount

theorem partition (a b : Nat) :
    minute «rabbi-yehudah-b-ilai» (a+b) ↔ minute «rabbi-yehudah-b-ilai» a ∨ minute «rabbi-yehudah-b-ilai» b := by
  simp [minute]
  omega

theorem initial (n : Nat) :
    minute «rabbi-yehudah-b-ilai» n ∧ (∀ k, k < n → ¬minute «rabbi-yehudah-b-ilai» k) ↔ n = 1 := by
  simp only [minute,true_and]
  constructor
  · rintro ⟨a,h⟩
    have k := h 1
    omega
  · intro a
    constructor
    · omega
    · intro k h
      omega

end Talmud.SmallestMeasure
