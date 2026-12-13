import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 18a:6-8. A central gap between beams is compared to a gap at the side. The rabbinic status of beams limits the analogy.
MODEL: Test the quoted beam standard alone in whole handbreadths for opposing spans reaching at most the total width.
-/
namespace Talmud.LavudCombinedGap
open Catalog

def test (w x y : Nat) := x+y≤w ∧ w-(x+y)<3

theorem criterion (w x y : Nat) (h : x+y≤w) :
    test w x y ↔ w≤x+y+2 := by
  simp [test] at * <;> grind

theorem boundary (w x y : Nat) (h : ¬test w x y) (q : x+y≤w) :
    test w (x+1) y ↔ w=x+y+3 := by
  simp [test] at * <;> grind

end Talmud.LavudCombinedGap
