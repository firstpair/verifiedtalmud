import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 6:3:2. Rabbi Meir exempts the listed tradespeople after the fact. The Sages distinguish professional practice.
MODEL: Model prohibited but exempt carriage in these positions and test the difference from the Sages’ exemption for others, using actual carriage, matching occupation and customary professional placement.
-/
namespace Talmud.ArtisanMarkException
open Catalog

def test (v : Person) (c o p : Prop) := v=«rabbi-meir» ∧ (c ∧ ¬(c ∧ ¬(o ∧ p)))

theorem criterion (c o p : Prop) :
    test «rabbi-meir» c o p ↔ c ∧ o ∧ p := by
  simp [test] at * <;> grind

theorem boundary (c o p : Prop) (h : c) :
    ¬test «rabbi-meir» c o p ↔ ¬o ∨ ¬p := by
  simp [test] at * <;> grind

end Talmud.ArtisanMarkException
