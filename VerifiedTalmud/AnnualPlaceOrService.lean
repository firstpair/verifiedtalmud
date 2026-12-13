import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 5:7:2. Rabbi Yehuda applies the order requirement by place and the Sages by service as Rabbi Yoḥanan explains.
MODEL: Compare failure due to a premature act alone, using separate annual-place and annual-service flags.
-/
namespace Talmud.AnnualPlaceOrService
open Catalog

def test (v : Person) (a p s r : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (a ∧ ((¬r ∧ p) ∨ (r ∧ s)))

theorem criterion (a p s : Prop) :
    test «rabbi-yehudah-b-ilai» a p s True ∧ ¬test «rabbi-yehudah-b-ilai» a p s False ↔ a ∧ s ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (a p s : Prop) (q : p → s) :
    test «rabbi-yehudah-b-ilai» a p s False → test «rabbi-yehudah-b-ilai» a p s True := by
  simp [test] at * <;> grind

end Talmud.AnnualPlaceOrService
