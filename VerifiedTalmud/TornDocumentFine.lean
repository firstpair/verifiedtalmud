import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 6:6:4. Rabbi Hanania and Rabbi Mana divide over tearing another’s documents, one invoking a fine and one analogizing suppression of witnesses.
MODEL: The assignment of the two opinions is unknown. Test a fine for unauthorized tearing against ordinary recovery under the analogy of suppressed testimony. Do not extend the fine to seizure.
-/
namespace Talmud.TornDocumentFine
open Catalog

def test (f t r : Prop) := r ∨ f ∧ t

theorem criterion (t r : Prop) :
    test True t r ∧ ¬test False t r ↔ t ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (f t : Prop) :
    (test f t False ↔ test f False False) ↔ ¬f ∨ ¬t := by
  simp [test] at * <;> grind

end Talmud.TornDocumentFine
