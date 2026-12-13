import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 109a:3. Zeiri’s permission for already drinkable wine and water is applied by analogy to something edible as it stands.
MODEL: Track readiness for consumption alone and assume the operation never removes readiness. This tests the proposed analogy rather than all Sabbath work.
-/
namespace Talmud.StrainingWithoutChange
open Catalog

def test (v : Person) (before after : Prop) := v=«zeiri» ∧ (before → after) ∧ ¬(¬before ∧ after)

theorem criterion (a b : Prop) :
    test «zeiri» a b ↔ (a ↔ b) := by
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) (_h : test «zeiri» a b) :
    test «zeiri» b c ↔ test «zeiri» a c := by
  simp [test] at * <;> grind

end Talmud.StrainingWithoutChange
