import VerifiedTalmud.Catalog

namespace Talmud.GuidedSteps
open Catalog
set_option autoImplicit false

def assisted (p : Person) (steps drags total : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ steps + drags = total ∧ drags = 0

theorem join (a b c d : Nat) :
    assisted «rabbi-yehudah-b-ilai» (a+c) (b+d) (a+b+(c+d)) ↔
      assisted «rabbi-yehudah-b-ilai» a b (a+b) ∧ assisted «rabbi-yehudah-b-ilai» c d (c+d) := by
  simp [assisted]
  omega

theorem missing (steps total : Nat) :
    (∃ d, assisted «rabbi-yehudah-b-ilai» steps d total) ↔ steps = total := by
  simp [assisted]

end Talmud.GuidedSteps
