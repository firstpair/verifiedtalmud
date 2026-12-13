import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 7:5:6. Rabbi Judah’s exclusion of the gentile’s fourth-year vineyard receives an expansive reading challenged by a narrower possibility.
MODEL: Compare the total exclusion with just removing the fifth and removal duty. Track an independent remaining obligation, without deciding which derivation is accepted.
-/
namespace Talmud.VineyardDerivationScope
open Catalog

def test (v : Person) (f b r n : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (¬f ∧ ¬b ∧ (¬n → ¬r))

theorem criterion (f b r : Prop) :
    test «rabbi-yehudah-b-ilai» f b r True ∧ ¬test «rabbi-yehudah-b-ilai» f b r False ↔ ¬f ∧ ¬b ∧ r := by
  simp [test] at * <;> grind

theorem boundary (f b r : Prop) (h : test «rabbi-yehudah-b-ilai» f b r False) :
    test «rabbi-yehudah-b-ilai» f b (¬r) True ∧ ¬test «rabbi-yehudah-b-ilai» f b (¬r) False := by
  simp [test] at * <;> grind

end Talmud.VineyardDerivationScope
