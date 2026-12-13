import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 36b:4. Rabbi Yehuda limits the direction of the eruv when just one of the two arriving sages is the person’s teacher.
MODEL: For two arrivals let e and f mark teachers on the two sides. Test whether choosing east is permitted, using unrestricted choice when neither is a teacher. West reverses the inputs.
-/
namespace Talmud.TeacherDirectionChoice
open Catalog

def test (v : Person) (e f : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ((f → e))

theorem criterion (e f : Prop) :
    test «rabbi-yehudah-b-ilai» e f ∧ test «rabbi-yehudah-b-ilai» f e ↔ (e ↔ f) := by
  simp [test] at * <;> grind

theorem boundary (e f : Prop) :
    test «rabbi-yehudah-b-ilai» e f ∧ ¬test «rabbi-yehudah-b-ilai» f e ↔ e ∧ ¬f := by
  simp [test] at * <;> grind

end Talmud.TeacherDirectionChoice
