import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 36b:8. The Sages counter Rabbi Yehuda’s presumptive teacher preference with possible preference for the colleague.
MODEL: Assume both directions available, one teacher and one colleague. Compare fixed selection with a chooser’s actual preference, using t for travel toward the teacher.
-/
namespace Talmud.TeacherPriorityCountercase
open Catalog

def test (v : Person) (f t p : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ((t ↔ f ∨ p))

theorem criterion (t p : Prop) :
    test «rabbi-yehudah-b-ilai» True t p ∧ ¬test «rabbi-yehudah-b-ilai» False t p ↔ t ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (f t : Prop) :
    test «rabbi-yehudah-b-ilai» f t True ∧ test «rabbi-yehudah-b-ilai» f t False ↔ f ∧ t := by
  simp [test] at * <;> grind

end Talmud.TeacherPriorityCountercase
