import VerifiedTalmud.Catalog

namespace Talmud.TrampledMark
open Catalog
set_option autoImplicit false

def sign (p : Person) (a s : Prop) := p=«rava» ∧ (¬a ∨ s)

theorem difference (a : Prop) : sign «rava» a True ∧ ¬sign «rava» a False ↔ a := by
  unfold sign at *
  grind

theorem common (a s : Prop) (x : ¬sign «rava» a s) : sign «rava» False s ∧ sign «rava» a True ∧ a := by
  unfold sign at *
  grind

end Talmud.TrampledMark
