import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 7:2:5. Rabbi Jonah adduces animal food against equating seventh-year sanctity and orlah.
MODEL: Represent the fodder example with seventh-year applicability and no orlah. Test transfer principles on a two-case domain including a further disputed product, without settling the balsam question.
-/
namespace Talmud.FodderAnalogyFailure
open Catalog

def test (v : Person) (s o : Prop) := v=«rabbi-yonah» ∧ (s ∧ ¬o)

theorem criterion (s o x y : Prop) (q : test «rabbi-yonah» s o) :
    ¬((s → o) ∧ (x → y)) ∧ (((o → s) ∧ (y → x)) ↔ (y → x)) := by
  simp [test] at * <;> grind

theorem boundary (s o x y : Prop) (q : test «rabbi-yonah» s o) :
    ¬((o → s) ∧ (y → x)) ↔ y ∧ ¬x := by
  simp [test] at * <;> grind

end Talmud.FodderAnalogyFailure
