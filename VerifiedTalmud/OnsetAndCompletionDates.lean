import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 1:4:6. Rabbi Jeremiah transmits the choice between the ninth as onset and tenth as completion.
MODEL: Shift both dates by a common nonnegative baseline for comparisons across consecutive days.
-/
namespace Talmud.OnsetAndCompletionDates
open Catalog

def test (v w : Person) (b d t : Nat) := v=«rabbi-yirmeyah» ∧ w=«rabbi-chiyya-b-abba» ∧ (d=b+9 ∧ t=b+10)

theorem criterion (b d t : Nat) (h : test «rabbi-yirmeyah» «rabbi-chiyya-b-abba» b d t) :
    t=d+1 ∧ d-2=b+7 := by
  simp [test,«rabbi-yirmeyah»,«rabbi-chiyya-b-abba»] at * <;> grind

theorem boundary (b d t x : Nat) (h : test «rabbi-yirmeyah» «rabbi-chiyya-b-abba» b d t) :
    d≤x ∧ x<t ↔ x=d := by
  simp [test,«rabbi-yirmeyah»,«rabbi-chiyya-b-abba»] at * <;> grind

end Talmud.OnsetAndCompletionDates
