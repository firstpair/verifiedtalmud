import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 3:1:7. Samuel bar Isaac’s argument compares ten and a half cubits for seeds with twelve for melons.
MODEL: Use half-cubits. Test the relative strictness of the distance requirements underlying the inference about a boundary wall.
-/
namespace Talmud.MelonBoundaryArgument
open Catalog

def test (v : Person) (melon : Prop) (gap : Nat) := v=«rabbi-shmuel-b-yitzhak» ∧ (melon ∧ 24≤gap ∨ ¬melon ∧ 21≤gap)

theorem criterion (d : Nat) :
    test «rabbi-shmuel-b-yitzhak» False d ∧ ¬test «rabbi-shmuel-b-yitzhak» True d ↔ 21≤d ∧ d≤23 := by
  simp [test] at * <;> grind

theorem boundary (d : Nat) :
    test «rabbi-shmuel-b-yitzhak» False d ↔ test «rabbi-shmuel-b-yitzhak» True (d+3) := by
  simp [test] at * <;> grind

end Talmud.MelonBoundaryArgument
