import VerifiedTalmud.Catalog

namespace Talmud.ExaminerException
open Catalog
set_option autoImplicit false

def equated (p : Person) (q e i : Prop) := p=«rav-yosef-b-chiyya» ∧ (q → (e ↔ i))

theorem conflict (q e i : Prop) (h : equated «rav-yosef-b-chiyya» q e i) (d : i) (x : ¬e) : ¬q := by
  unfold equated at *
  grind

theorem scope : equated «rav-yosef-b-chiyya» True True True ∧ equated «rav-yosef-b-chiyya» False False True := by
  unfold equated at *
  grind

end Talmud.ExaminerException
