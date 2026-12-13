import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 12b:4-5. Rabbi Shimon invokes Yom Kippur against Rabbi Judah’s requirement that the frontplate be worn.
MODEL: Test acceptance solely on the alternatives raised. The communal exception can explain acceptance independently of the frontplate. No ruling on intercalation.
-/
namespace Talmud.FrontplateCounterexample
open Catalog

def test (v : Person) (w c : Prop) := v=«shimon-bar-yochai» ∨ v=«rabbi-yehudah-b-ilai» ∧ (w ∨ c)

theorem criterion (w c : Prop) :
    test «shimon-bar-yochai» w c ∧ ¬test «rabbi-yehudah-b-ilai» w c ↔ ¬w ∧ ¬c := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (w c : Prop) (q : test «rabbi-yehudah-b-ilai» w c) (h : ¬w) :
    c ∧ (test «rabbi-yehudah-b-ilai» False c ↔ test «rabbi-yehudah-b-ilai» True c) := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.FrontplateCounterexample
