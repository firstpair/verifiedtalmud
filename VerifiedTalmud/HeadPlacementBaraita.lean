import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 23b:20-21. Rav Yehuda reports Shmuel’s permissive head placement while the baraita adds a separation condition when one’s wife is present.
MODEL: Restrict to the head placement under discussion. Let p denote presence and x and y the two height levels in handbreadths. Compare the baraita with the reported permission rather than deciding between them.
-/
namespace Talmud.HeadPlacementBaraita
open Catalog

def test (v w : Person) (b p : Prop) (x y : Nat) := v=«rav-yehudah-b-yechezkel» ∧ w=«shmuel-(amora)» ∧ (b ∧ p → x+3≤y ∨ y+3≤x)

theorem criterion (p : Prop) (x y : Nat) :
    test «rav-yehudah-b-yechezkel» «shmuel-(amora)» False p x y ∧ ¬test «rav-yehudah-b-yechezkel» «shmuel-(amora)» True p x y ↔ p ∧ x<y+3 ∧ y<x+3 := by
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

theorem boundary (p : Prop) (x y k : Nat) (a : x≤y) (h : ¬test «rav-yehudah-b-yechezkel» «shmuel-(amora)» True p x y) :
    test «rav-yehudah-b-yechezkel» «shmuel-(amora)» True p x (y+k) ↔ x+3-y≤k := by
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

end Talmud.HeadPlacementBaraita
