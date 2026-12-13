import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 2:6:1-2. Rabbi Yohanan qualifies unrestricted immersion by a relation to all grades after the Mishnah’s lower-grade rule.
MODEL: Index the five named levels from zero to four. Model a specific established grade g and the alternative unrestricted case u satisfying the qualification. Test use at target t.
-/
namespace Talmud.ImmersionGradeUpgrade
open Catalog

def test (v : Person) (u : Prop) (g t : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (g≤4 ∧ t≤4 ∧ (u ∨ t≤g))

theorem criterion (g t : Nat) :
    test «rabbi-yochanan-b-napacha» True g t ∧ ¬test «rabbi-yochanan-b-napacha» False g t ↔ g<t ∧ t≤4 := by
  simp [test] at * <;> grind

theorem boundary (g t k : Nat) (h : test «rabbi-yochanan-b-napacha» True g t) :
    test «rabbi-yochanan-b-napacha» False (g+k) t ↔ t-g≤k ∧ k≤4-g := by
  simp [test] at * <;> omega

end Talmud.ImmersionGradeUpgrade
