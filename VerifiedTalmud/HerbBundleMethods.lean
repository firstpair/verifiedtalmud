import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 128a:12-13. Rabbi Yehuda distinguishes picking by utensil from rubbing a large amount by utensil.
MODEL: For the named herbs distinguish fodder designation from fuel. Test only the stated exclusions with rubbing versus picking and large versus small.
-/
namespace Talmud.HerbBundleMethods
open Catalog

def test (v : Person) (f r u l : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (f ∧ ¬(u ∧ (¬r ∨ l)))

theorem criterion (f u l : Prop) :
    test «rabbi-yehudah-b-ilai» f True u l ∧ ¬test «rabbi-yehudah-b-ilai» f False u l ↔ f ∧ u ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (f r u l : Prop) (h : test «rabbi-yehudah-b-ilai» f r u l) :
    test «rabbi-yehudah-b-ilai» f r False True ∧ ¬test «rabbi-yehudah-b-ilai» False r u l := by
  simp [test] at * <;> grind

end Talmud.HerbBundleMethods
