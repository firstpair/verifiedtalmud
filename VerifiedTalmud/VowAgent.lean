import VerifiedTalmud.Catalog

namespace Talmud.VowAgent
open Catalog
set_option autoImplicit false

def release (p : Person) (s o : Prop) := p=«rava» ∧ (¬s ∧ o)

theorem exclude (s o : Prop) (x : release «rava» s o) : ¬release «rava» o s ∧ (s ∨ o) := by
  unfold release at *
  grind

theorem failure (s o : Prop) (x : s ∨ o) : ¬release «rava» s o ↔ s := by
  unfold release at *
  grind

end Talmud.VowAgent
