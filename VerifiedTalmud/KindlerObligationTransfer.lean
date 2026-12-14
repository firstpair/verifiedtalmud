import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 23a:2. Rabbi Yehoshua ben Levi grounds women’s obligation in inclusion in the miracle, and the discussion takes lighting as decisive.
MODEL: Assume other requirements met. Contrast a lighting test and a hypothetical placement test using the respective actors’ obligation.
-/
namespace Talmud.KindlerObligationTransfer
open Catalog

def test (v : Person) (l k o : Prop) := v=«rabbi-yehoshua-b-levi» ∧ (((l ∧ k) ∨ (¬l ∧ o)))

theorem criterion (k o : Prop) :
    ¬(test «rabbi-yehoshua-b-levi» True k o ↔ test «rabbi-yehoshua-b-levi» False k o) ↔ (k ↔ ¬o) := by
  simp [test] at * <;> grind

theorem boundary (l o : Prop) :
    test «rabbi-yehoshua-b-levi» l True o ∧ ¬test «rabbi-yehoshua-b-levi» l False o ↔ l := by
  simp [test] at * <;> grind

end Talmud.KindlerObligationTransfer
