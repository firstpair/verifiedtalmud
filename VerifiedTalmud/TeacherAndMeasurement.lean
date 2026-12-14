import VerifiedTalmud.Catalog

namespace Talmud.TeacherAndMeasurement
open Catalog
set_option autoImplicit false

def consistent (p : Person) (t b l : Prop) := p=«rabbi-meir» ∧ ((t → ¬b) ∧ (l → b))

theorem separation (t b l : Prop) (x : consistent «rabbi-meir» t b l) (y : t) : ¬b ∧ ¬l := by
  unfold consistent at *
  grind

theorem hearing (t : Prop) : consistent «rabbi-meir» t False False ∧ (consistent «rabbi-meir» t True True ↔ ¬t) := by
  unfold consistent at *
  grind

end Talmud.TeacherAndMeasurement
