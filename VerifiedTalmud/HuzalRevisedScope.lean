import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 92a:9. Rav’s report from Rabbi Hiyya on head carriage is successively narrowed to Huzal and finally rejected as atypical.
MODEL: Compare the local and general custom tests explicitly considered, not the practical law.
-/
namespace Talmud.HuzalRevisedScope
open Catalog

def test (v w : Person) (l g a : Prop) := v=«rav» ∧ w=«rabbi-chiyya» ∧ (a ∧ l ∨ ¬a ∧ g)

theorem criterion (l g : Prop) :
    test «rav» «rabbi-chiyya» l g True ∧ ¬test «rav» «rabbi-chiyya» l g False ↔ l ∧ ¬g := by
  simp [test,«rav»,«rabbi-chiyya»] at * <;> grind

theorem boundary (l g : Prop) :
    (test «rav» «rabbi-chiyya» l g True ↔ test «rav» «rabbi-chiyya» l g False) ↔ (l ↔ g) := by
  simp [test,«rav»,«rabbi-chiyya»] at * <;> grind

end Talmud.HuzalRevisedScope
