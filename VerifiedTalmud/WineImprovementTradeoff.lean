import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 11:1:1. Rabbi Yehuda permits cooking teruma wine because of improvement despite the opposing volume objection.
MODEL: Compare cases with actual reduction and distinguish improvement from lack of reduction. Test only the stated rationales.
-/
namespace Talmud.WineImprovementTradeoff
open Catalog

def test (v : Person) (r i g : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (¬r ∨ (i ∧ g))

theorem criterion (r i : Prop) :
    test «rabbi-yehudah-b-ilai» r i True ∧ ¬test «rabbi-yehudah-b-ilai» r i False ↔ r ∧ i := by
  simp [test] at * <;> grind

theorem boundary (r g : Prop) :
    (test «rabbi-yehudah-b-ilai» r True g ↔ test «rabbi-yehudah-b-ilai» r False g) ↔ ¬r ∨ ¬g := by
  simp [test] at * <;> grind

end Talmud.WineImprovementTradeoff
