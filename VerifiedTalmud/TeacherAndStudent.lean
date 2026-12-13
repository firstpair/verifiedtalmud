import VerifiedTalmud.Catalog

namespace Talmud.TeacherAndStudent
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 2:4:3.
MODELING: Apply Yehuda ben Pazi's sufficient condition to both people, then add Jonah’s contrast of teacher and student. Do not take the condition as necessary. -/

def criterion (p : Person) (teacher : Prop) (pupil : Prop) (teacherAvoids : Prop) (pupilAvoids : Prop) := p=«rabbi-yehudah-b-pazi» ∧ (teacherAvoids → teacher) ∧ (pupilAvoids → pupil)

def contrast (p : Person) (teacher : Prop) (pupil : Prop) := p=«rabbi-yonah» ∧ teacher ∧ ¬pupil

theorem distinguishingInference (teacher : Prop) (pupil : Prop) (teacherAvoids : Prop) (pupilAvoids : Prop) : criterion «rabbi-yehudah-b-pazi» teacher pupil teacherAvoids pupilAvoids → contrast «rabbi-yonah» teacher pupil → ¬pupilAvoids ∧ ¬(teacher → pupil) := by
  unfold criterion contrast at *
  grind

theorem noConverse (teacher : Prop) (pupil : Prop) (teacherAvoids : Prop) (pupilAvoids : Prop) : criterion «rabbi-yehudah-b-pazi» teacher pupil teacherAvoids pupilAvoids → contrast «rabbi-yonah» teacher pupil → criterion «rabbi-yehudah-b-pazi» teacher pupil True pupilAvoids ∧ criterion «rabbi-yehudah-b-pazi» teacher pupil False pupilAvoids := by
  unfold criterion contrast at *
  grind

end Talmud.TeacherAndStudent
