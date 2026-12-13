import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 46a:12-13. Rava explains Rabbi Yehuda by the source of the oath while the sages distinguish disputes over the fixed amount.
MODEL: Use Torah versus rabbinic origin and fixed-amount versus ordinary payment as independent dimensions for the ordinance allowing a worker to swear and collect, conditional on an underlying oath.
-/
namespace Talmud.WageOathTwoDimensions
open Catalog

def test (v w : Person) (t f r : Prop) := v=«rava» ∧ w=«rabbi-yehudah-b-ilai» ∧ ((r ∧ t ∨ ¬r ∧ ¬f))

theorem criterion (t f : Prop) :
    (test «rava» «rabbi-yehudah-b-ilai» t f True ↔ test «rava» «rabbi-yehudah-b-ilai» t f False) ↔ (t ↔ ¬f) := by
  simp [test,«rava»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (t f : Prop) :
    (test «rava» «rabbi-yehudah-b-ilai» t f True ∧ ¬test «rava» «rabbi-yehudah-b-ilai» t f False ↔ t ∧ f) ∧ (test «rava» «rabbi-yehudah-b-ilai» t f False ∧ ¬test «rava» «rabbi-yehudah-b-ilai» t f True ↔ ¬t ∧ ¬f) := by
  simp [test,«rava»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.WageOathTwoDimensions
