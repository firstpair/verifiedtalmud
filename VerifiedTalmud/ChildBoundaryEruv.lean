import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 3:2:4. Samuel names nine or ten and Rabbi Yose limits that qualification to boundary eruvin.
MODEL: Compare both possible age cutoffs in completed years for otherwise eligible children, without turning an approximate age into an exact ruling.
-/
namespace Talmud.ChildBoundaryEruv
open Catalog

def test (v : Person) (b c : Prop) (a : Nat) := v=«shmuel-(amora)» ∧ (¬b ∨ (c ∧ 10≤a) ∨ (¬c ∧ 9≤a))

theorem criterion (b : Prop) (a : Nat) :
    test «shmuel-(amora)» b False a ∧ ¬test «shmuel-(amora)» b True a ↔ b ∧ a=9 := by
  simp [test] at * <;> grind

theorem boundary (c : Prop) (a : Nat) :
    test «shmuel-(amora)» False c a ∧ ¬test «shmuel-(amora)» True c a ↔ a<9 ∨ (a=9 ∧ c) := by
  simp [test] at * <;> grind

end Talmud.ChildBoundaryEruv
