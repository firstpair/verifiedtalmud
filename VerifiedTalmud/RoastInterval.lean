import VerifiedTalmud.Catalog

namespace Talmud.RoastInterval
open Catalog
set_option autoImplicit false

def enough (p : Person) (left raw roast : Nat) :=
  raw+roast ≤ left ∨ (p = «rabbi-akiva» ∧ raw ≤ left)

theorem window (l r d : Nat) : enough «rabbi-akiva» l r d ∧ l < r+d ↔ r ≤ l ∧ l-r < d := by
  unfold enough at *
  grind

theorem existsGap (r d : Nat) : (∃ l, enough «rabbi-akiva» l r d ∧ l < r+d) ↔ 0 < d := by
  simp only [window]
  constructor
  · rintro ⟨_,_,h⟩
    omega
  · intro h
    exact ⟨r,by omega,by omega⟩

end Talmud.RoastInterval
