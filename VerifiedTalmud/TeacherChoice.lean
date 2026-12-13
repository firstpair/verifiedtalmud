import VerifiedTalmud.Catalog

namespace Talmud.TeacherChoice
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 3:6:1.
MODELING: Fix an arrival on each side and compare the conditional choice between the two sages. Where neither is a teacher retain the general choice. A teacher designation concerns the particular traveler. -/

def mayChoose (p : Person) (thisTeacher otherTeacher : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ (otherTeacher → thisTeacher)

theorem free (a b : Prop) :
    (mayChoose «rabbi-yehudah-b-ilai» a b ∧ mayChoose «rabbi-yehudah-b-ilai» b a)
    ↔ (a ↔ b) := by
  unfold mayChoose
  grind

theorem forced (a b : Prop) :
    (mayChoose «rabbi-yehudah-b-ilai» a b ∧ ¬mayChoose «rabbi-yehudah-b-ilai» b a)
    ↔ a ∧ ¬b := by
  unfold mayChoose
  grind

theorem choiceRemains (a b : Prop) :
    mayChoose «rabbi-yehudah-b-ilai» a b ∨ mayChoose «rabbi-yehudah-b-ilai» b a := by
  unfold mayChoose
  grind

end Talmud.TeacherChoice
