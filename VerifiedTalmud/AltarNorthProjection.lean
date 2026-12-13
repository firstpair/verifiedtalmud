import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 58a:1-4. Rabbi Yose treats the entire altar as north while Rabbi Yose son of Rabbi Yehuda divides it and excludes the corresponding ground.
MODEL: Test only altar cases for the first opinion and the paired ground challenge for the second. Half assignment excludes an exact dividing line.
-/
namespace Talmud.AltarNorthProjection
open Catalog

def test (v : Person) (a n : Prop) := a ∧ (v=«rabbi-yose-b-chalafta» ∨ v=«rabbi-yose-b-yehudah» ∧ n)

theorem criterion (a n : Prop) :
    test «rabbi-yose-b-chalafta» a n ∧ ¬test «rabbi-yose-b-yehudah» a n ↔ a ∧ ¬n := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem boundary (a n : Prop) (q : test «rabbi-yose-b-yehudah» a n) :
    test «rabbi-yose-b-chalafta» a n ∧ ¬test «rabbi-yose-b-yehudah» False n ∧ ¬test «rabbi-yose-b-yehudah» a (¬n) := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.AltarNorthProjection
