import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 72b:15. Rabbi Yose and Rabbi Yehuda disagree on the convert’s first proposed marriage and the passage lists a priest’s daughter separately.
MODEL: Compare only the two named alternatives for the convert without importing the next page’s derivation.
-/
namespace Talmud.ConvertExceptionScope
open Catalog

def test (v : Person) (first priest : Prop) := v=«rabbi-yose-b-chalafta» ∧ (first ∨ priest) ∨ v=«rabbi-yehudah-b-ilai» ∧ priest

theorem criterion (f p : Prop) :
    test «rabbi-yose-b-chalafta» f p ∧ ¬test «rabbi-yehudah-b-ilai» f p ↔ f ∧ ¬p := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (f p : Prop) :
    test «rabbi-yose-b-chalafta» f p ∧ test «rabbi-yehudah-b-ilai» f p ↔ p := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.ConvertExceptionScope
