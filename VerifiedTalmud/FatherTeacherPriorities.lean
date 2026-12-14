import VerifiedTalmud.Catalog

namespace Talmud.FatherTeacherPriorities
open Catalog
set_option autoImplicit false

def fatherFirst (e s l r : Prop) := ((l ↔ e) ∧ (r ↔ s))

theorem asymmetry (e s l r : Prop) (x : fatherFirst e s l r) (a : e → s) : (l → r) ∧ (r ∧ ¬l ↔ s ∧ ¬e) := by
  unfold fatherFirst at *
  grind

theorem equal (e s l r : Prop) (x : fatherFirst e s l r) : ((l ↔ r) ↔ (e ↔ s)) := by
  unfold fatherFirst at *
  grind

end Talmud.FatherTeacherPriorities
