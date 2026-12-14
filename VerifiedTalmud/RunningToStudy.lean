import VerifiedTalmud.Catalog

namespace Talmud.RunningToStudy
open Catalog
set_option autoImplicit false

def exceptions (p : Person) (s l b : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ((l → b) ∧ (s ∧ ¬l → ¬b))

theorem distinguish (l b : Prop) (h : exceptions «rabbi-yehoshua-b-levi» True l b) : (b ↔ l) ∧ ¬(¬l ∧ b) := by
  unfold exceptions at *
  grind

theorem otherDays (s l : Prop) : (exceptions «rabbi-yehoshua-b-levi» s l True ∧ exceptions «rabbi-yehoshua-b-levi» s l False) ↔ ¬s ∧ ¬l := by
  unfold exceptions at *
  grind

end Talmud.RunningToStudy
