import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 16a:2-3. Rabbi Abba interprets Rabbi Meir’s prohibition through an affirmative dedication followed by refusal.
MODEL: Compare that reading to express negation of offering status. Track the dedication ground alone.
-/
namespace Talmud.OfferingWordNegation
open Catalog

def test (v w : Person) (a n r : Prop) := v=«rabbi-meir» ∧ w=«rabbi-abba» ∧ ((r ↔ a ∧ ¬n))

theorem criterion (a n : Prop) :
    test «rabbi-meir» «rabbi-abba» a n False ∧ test «rabbi-meir» «rabbi-abba» a False True ↔ a ∧ n := by
  simp [test,«rabbi-meir»,«rabbi-abba»] at * <;> grind

theorem boundary (a r : Prop) :
    test «rabbi-meir» «rabbi-abba» a False r ∧ test «rabbi-meir» «rabbi-abba» a True r ↔ ¬a ∧ ¬r := by
  simp [test,«rabbi-meir»,«rabbi-abba»] at * <;> grind

end Talmud.OfferingWordNegation
