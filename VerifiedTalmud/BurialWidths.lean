import VerifiedTalmud.Catalog

namespace Talmud.BurialWidths
open Catalog
set_option autoImplicit false

def span (p : Person) (l r n : Nat) := p=«rav-shesha-b-rav-idi» ∧ (l=6 ∨ l=8) ∧ (r=6 ∨ r=8) ∧ n=l+6+r

theorem twenty (l r n : Nat) (h : span «rav-shesha-b-rav-idi» l r n) : n=20 ↔ l≠r := by
  unfold span at *
  grind

theorem eighteen (l r n : Nat) (h : span «rav-shesha-b-rav-idi» l r n) : n<20 ↔ l=6 ∧ r=6 ∧ n=18 := by
  unfold span at *
  grind

end Talmud.BurialWidths
