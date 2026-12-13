import VerifiedTalmud.Catalog

namespace Talmud.MaternalCategory
open Catalog
set_option autoImplicit false

def descent (p : Person) (m f : Prop) := p=«rabbi-yose-b-chanina» ∧ (m ∧ f)

theorem test (m f : Prop) : (f ∧ ¬descent «rabbi-yose-b-chanina» m f) ↔ f ∧ ¬m := by
  unfold descent at *
  grind

theorem compare (m f n : Prop) (x : descent «rabbi-yose-b-chanina» m f) (y : ¬descent «rabbi-yose-b-chanina» n f) : m ∧ ¬n := by
  unfold descent at *
  grind

end Talmud.MaternalCategory
