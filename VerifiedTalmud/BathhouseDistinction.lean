import VerifiedTalmud.Catalog

namespace Talmud.BathhouseDistinction
open Catalog
set_option autoImplicit false

def walk (p : Person) (v s : Prop) := p=«rava» ∧ (v → s)

theorem limit (v s : Prop) (x : walk «rava» v s) : ¬s → ¬v := by
  unfold walk at *
  grind

theorem prediction (s : Prop) : walk «rava» True s ∧ walk «rava» False s ↔ s := by
  unfold walk at *
  grind

end Talmud.BathhouseDistinction
