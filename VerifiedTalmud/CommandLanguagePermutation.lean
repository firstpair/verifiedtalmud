import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 56b:4-8. Rabbi Yohanan’s assignments of courts and idolatry are transposed in an alternative report.
MODEL: Use a courts flag for each of the two phrases, with the other value denoting idolatry. Compare whether the difference affects coverage.
-/
namespace Talmud.CommandLanguagePermutation
open Catalog

def test (v : Person) (r c g : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((r ∧ c ∧ ¬g ∨ ¬r ∧ ¬c ∧ g))

theorem criterion (c g : Prop) :
    test «rabbi-yochanan-b-napacha» True c g ∨ test «rabbi-yochanan-b-napacha» False c g ↔ ¬(c ↔ g) := by
  simp [test] at * <;> grind

theorem boundary (r c g : Prop) (q : test «rabbi-yochanan-b-napacha» r c g) :
    test «rabbi-yochanan-b-napacha» (¬r) g c ∧ ¬test «rabbi-yochanan-b-napacha» (¬r) c g := by
  simp [test] at * <;> grind

end Talmud.CommandLanguagePermutation
