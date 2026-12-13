import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 85a:5. Rav Pappa cites three overlapping lists of permitted pairings among the ten categories.
MODEL: Number the ten classes in their textual order from zero. Encode only explicit co-membership, without deriving a prohibition from silence.
-/
namespace Talmud.LineageOverlap
open Catalog

def test (v : Person) (x y : Nat) := v=«rav-pappa» ∧ ((x≤2 ∧ y≤2) ∨ (1≤x ∧ x≤5 ∧ 1≤y ∧ y≤5) ∨ (4≤x ∧ x≤9 ∧ 4≤y ∧ y≤9))

theorem bridge (m : Nat) :
    (test «rav-pappa» 0 m ∧ test «rav-pappa» m 3) ↔ m=1 ∨ m=2 := by
  simp [test] at * <;> omega

theorem distance (m n : Nat) :
    (test «rav-pappa» 0 m ∧ test «rav-pappa» m n ∧ test «rav-pappa» n 9) ↔ (m=1 ∨ m=2) ∧ (n=4 ∨ n=5) := by
  simp [test] at * <;> omega

end Talmud.LineageOverlap
