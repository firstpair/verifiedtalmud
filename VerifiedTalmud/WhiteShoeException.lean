import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 14b:12. Rabbi Yehuda adds a white shoe needing a craftsman to the explicit Festival exclusions.
MODEL: Compare the listed exclusions with and without the extra case, assuming a proposed Festival use. No permission is inferred for other reasons.
-/
namespace Talmud.WhiteShoeException
open Catalog

def test (v : Person) (nailed unfinished white artisan extra : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ¬nailed ∧ ¬unfinished ∧ (extra → ¬(white ∧ artisan))

theorem criterion (n u w a : Prop) :
    test «rabbi-yehudah-b-ilai» n u w a False ∧ ¬test «rabbi-yehudah-b-ilai» n u w a True ↔ ¬n ∧ ¬u ∧ w ∧ a := by
  simp [test] at * <;> grind

theorem boundary (n u w : Prop) :
    test «rabbi-yehudah-b-ilai» n u w False True ↔ test «rabbi-yehudah-b-ilai» n u w True False := by
  simp [test] at * <;> grind

end Talmud.WhiteShoeException
