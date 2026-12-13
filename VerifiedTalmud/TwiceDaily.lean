import VerifiedTalmud.Catalog

namespace Talmud.TwiceDaily
open Catalog
set_option autoImplicit false

/- Units are halves of the standard portion. Option (2,0) reflects
   the bracketed reading and is kept separate from the symmetric ones. -/
def options (p : Person) (a b : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧
    ((a = 2 ∧ b = 2) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 0))

theorem totals (a b : Nat) (h : options «rabbi-yochanan-b-napacha» a b) :
    (a+b = 4 ↔ b = 2) ∧ (a+b = 2 ↔ b < 2) := by
  have := h.2
  omega

theorem not_identified :
    ∃ a b c d, options «rabbi-yochanan-b-napacha» a b ∧
      options «rabbi-yochanan-b-napacha» c d ∧ a+b = c+d ∧ b ≠ d := by
  exact ⟨1,1,2,0,by simp [options]⟩

theorem evening_decides (a b c d : Nat)
    (h : options «rabbi-yochanan-b-napacha» a b)
    (k : options «rabbi-yochanan-b-napacha» c d) :
    (b = d ↔ a = c ∧ a+b = c+d) := by
  have := h.2
  have hk := k.2
  omega

end Talmud.TwiceDaily
