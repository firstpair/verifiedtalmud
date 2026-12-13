import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 121b:22-23. Huna requires collection for Yehuda’s olive measure and distinguishes two half measures on the hide.
MODEL: Express one olive as two half units and compare collection with residual separate pieces below threshold.
-/
namespace Talmud.CollectedOliveResidue
open Catalog

def test (v : Person) (authority : Person) (collected : Prop) (left right : Nat) := v=«rav-huna» ∧ authority=«rabbi-yehudah-b-ilai» ∧ (2≤left ∨ 2≤right ∨ collected ∧ 2≤left+right)

theorem criterion (l r : Nat) :
    test «rav-huna» «rabbi-yehudah-b-ilai» True l r ∧ ¬test «rav-huna» «rabbi-yehudah-b-ilai» False l r ↔ l=1 ∧ r=1 := by
  simp [test,«rav-huna»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (l r : Nat) (_s : l+r=2) :
    test «rav-huna» «rabbi-yehudah-b-ilai» False l r ↔ l=0 ∨ r=0 := by
  simp [test,«rav-huna»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.CollectedOliveResidue
