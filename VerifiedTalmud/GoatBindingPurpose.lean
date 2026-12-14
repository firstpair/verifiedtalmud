import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 53b:14. Rabbi Yose excludes bound goats while Rabbi Yehuda distinguishes the purpose.
MODEL: Record a proposed permission verdict for a goat bound for one of the two stated purposes. Drying is represented by true and milking by false.
-/
namespace Talmud.GoatBindingPurpose
open Catalog

def test (v : Person) (d p : Prop) := (v=«rabbi-yose-b-chalafta» ∧ ¬p) ∨ (v=«rabbi-yehudah-b-ilai» ∧ (p ↔ d))

theorem criterion (d p : Prop) :
    test «rabbi-yehudah-b-ilai» d p ∧ ¬test «rabbi-yose-b-chalafta» d p ↔ d ∧ p := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (d p : Prop) :
    (test «rabbi-yose-b-chalafta» d p ∧ test «rabbi-yehudah-b-ilai» d p) ↔ ¬d ∧ ¬p := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.GoatBindingPurpose
