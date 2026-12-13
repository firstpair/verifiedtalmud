import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 1:3:2. Rav Huna discusses charging the arched-wall amount after rebuilding with bricks and the continuing duty to rebuild.
MODEL: Model one fixed receipt a and repeated brick costs of b per rebuild, with no further receipts. Compare the initial rebuild with two further collapses as a cost consequence, not a new allocation rule.
-/
namespace Talmud.RebuildingArchedWall
open Catalog

def test (v : Person) (a b n : Nat) := v=«rav-huna» ∧ (b+n≤a)

theorem criterion (a b : Nat) :
    test «rav-huna» a b 0 ∧ ¬test «rav-huna» a b b ↔ b≤a ∧ a<2*b := by
  simp [test] at * <;> grind

theorem boundary (a b n : Nat) (q : test «rav-huna» a b n) :
    test «rav-huna» a b (n+2*b) ↔ 2*b≤a-(b+n) := by
  simp [test] at * <;> grind

end Talmud.RebuildingArchedWall
