import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 18a:8. Rav Hisda explains the single offering through repeated seventh-day recurrences.
MODEL: Track impurity within a restarted count before an offering becomes available. Use a separate count of intervening opportunities rather than inferring them from recurrence alone.
-/
namespace Talmud.SeventhDayRecurrence
open Catalog

def test (v w : Person) (r o : Nat) := v=«rav-chisda» ∧ w=«rabbi-yose-b-yehudah» ∧ (0<r ∧ o=0)

theorem criterion (r o a b : Nat) (h : 0<r) (q : 0<a) :
    test «rav-chisda» «rabbi-yose-b-yehudah» (r+a) (o+b) ↔ test «rav-chisda» «rabbi-yose-b-yehudah» r o ∧ test «rav-chisda» «rabbi-yose-b-yehudah» a b := by
  simp [test,«rav-chisda»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem boundary (r o : Nat) (h : test «rav-chisda» «rabbi-yose-b-yehudah» r o) :
    test «rav-chisda» «rabbi-yose-b-yehudah» (r+1) o ∧ ¬test «rav-chisda» «rabbi-yose-b-yehudah» r (o+1) := by
  simp [test,«rav-chisda»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.SeventhDayRecurrence
