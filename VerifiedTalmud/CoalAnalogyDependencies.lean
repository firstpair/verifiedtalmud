import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 5:6:4. Rabbi Jeremiah transmits Rabbi Pedat’s two patterns of inference for coals, the western light and the incense vessels.
MODEL: Use source flags c for the Day of Atonement coals and b for blood remainders. Model availability of the stated routes to the daily coals d, western light l and vessels i. Other routes remain outside the test.
-/
namespace Talmud.CoalAnalogyDependencies
open Catalog

def test (v w : Person) (c b d l i : Prop) := v=«rabbi-yirmeyah» ∧ w=«rabbi-pedat» ∧ ((d ↔ c) ∧ (l ↔ c) ∧ (i ↔ b))

theorem criterion (c b d l i : Prop) (q : test «rabbi-yirmeyah» «rabbi-pedat» c b d l i) :
    (d ↔ l) ∧ test «rabbi-yirmeyah» «rabbi-pedat» c (¬b) d l (¬i) := by
  simp [test,«rabbi-yirmeyah»,«rabbi-pedat»] at * <;> grind

theorem boundary (c b d l i : Prop) (q : test «rabbi-yirmeyah» «rabbi-pedat» c b d l i) :
    test «rabbi-yirmeyah» «rabbi-pedat» b c d l i ↔ (c ↔ b) := by
  simp [test,«rabbi-yirmeyah»,«rabbi-pedat»] at * <;> grind

end Talmud.CoalAnalogyDependencies
