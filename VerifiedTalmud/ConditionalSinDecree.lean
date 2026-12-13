import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 10a:13-15. Rabbi Judah’s reading of the house passage motivates testing a prediction against a conditional rule for the king.
MODEL: The comparison is dialectical. Test a decree requiring the event versus a conditional duty triggered only by the event, without attributing inevitability to Rabbi Judah himself.
-/
namespace Talmud.ConditionalSinDecree
open Catalog

def test (v : Person) (d s o : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ((d → s) ∧ (s → o))

theorem criterion (s o : Prop) :
    test «rabbi-yehudah-b-ilai» False s o ∧ ¬test «rabbi-yehudah-b-ilai» True s o ↔ ¬s := by
  simp [test] at * <;> grind

theorem boundary (d s o : Prop) (q : test «rabbi-yehudah-b-ilai» d s o) (h : ¬o) :
    ¬d ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.ConditionalSinDecree
