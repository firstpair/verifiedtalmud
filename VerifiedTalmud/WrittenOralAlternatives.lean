import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 1:8:11. Rabbi Yohanan and Rabbi Yudan son of Rabbi Shimon are paired without assignment of the covenant and reward readings.
MODEL: Treat each reading as making both modes of observance necessary and jointly sufficient for its respective outcome. Test their simultaneous predictions without deciding which is Rabbi Yohanan’s.
-/
namespace Talmud.WrittenOralAlternatives
open Catalog

def test (v : Person) (o p c r : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((c ↔ o ∧ p) ∧ (r ↔ o ∧ p))

theorem criterion (o p c r : Prop) (h : test «rabbi-yochanan-b-napacha» o p c r) :
    (c ↔ r) ∧ test «rabbi-yochanan-b-napacha» o p r c := by
  simp [test] at * <;> grind

theorem boundary (o p c r : Prop) (h : test «rabbi-yochanan-b-napacha» o p c r) :
    test «rabbi-yochanan-b-napacha» (¬o) p c r ↔ ¬p := by
  simp [test] at * <;> grind

end Talmud.WrittenOralAlternatives
