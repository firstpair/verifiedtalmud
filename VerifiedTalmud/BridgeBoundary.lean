import VerifiedTalmud.Catalog

namespace Talmud.BridgeBoundary
open Catalog
set_option autoImplicit false

def boundary (p : Person) (l n : Nat) := p=«rav-pappa» ∧ n=l ∨ p=«rav-yosef-b-chiyya» ∧ n=2

theorem same (l n : Nat) : (boundary «rav-pappa» l n ∧ boundary «rav-yosef-b-chiyya» l n) ↔ l=2 ∧ n=2 := by
  have distinct : «rav-pappa» ≠ «rav-yosef-b-chiyya» := by decide
  unfold boundary at *
  grind

theorem variation (l m n : Nat) (x : boundary «rav-pappa» l n) (h : l≠m) : ¬boundary «rav-pappa» m n ∧ (boundary «rav-yosef-b-chiyya» l 2 ∧ boundary «rav-yosef-b-chiyya» m 2) := by
  have distinct : «rav-pappa» ≠ «rav-yosef-b-chiyya» := by decide
  unfold boundary at *
  grind

end Talmud.BridgeBoundary
