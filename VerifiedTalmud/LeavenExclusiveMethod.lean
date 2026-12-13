import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 2:1:12. Rabbi Judah’s exclusive disposal rule faces the objection that stringency could prevent compliance.
MODEL: Require completed disposal and model reliance on the specified method as necessary under the proposed inference, with availability required for its use.
-/
namespace Talmud.LeavenExclusiveMethod
open Catalog

def test (v : Person) (d b a : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (d ∧ (d → b) ∧ (b → a))

theorem criterion (d b a : Prop) (h : test «rabbi-yehudah-b-ilai» d b a) :
    a ∧ ¬test «rabbi-yehudah-b-ilai» d b False := by
  simp [test] at * <;> grind

theorem boundary (d b : Prop) (q : d) :
    ¬test «rabbi-yehudah-b-ilai» d b False ∧ (test «rabbi-yehudah-b-ilai» d b True ↔ b) := by
  simp [test] at * <;> grind

end Talmud.LeavenExclusiveMethod
