import VerifiedTalmud.Catalog

namespace Talmud.ImportedStatus
open Catalog
set_option autoImplicit false

def basis (p : Person) (f c : Prop) := p=«rava» ∧ f ∧ c

theorem rare (f : Prop) : ¬basis «rava» f False ∧ (basis «rava» f True ↔ f) := by
  unfold basis at *
  grind

theorem need (f c : Prop) (x : f ∨ c) : ¬basis «rava» f c ↔ (f ↔ ¬c) := by
  unfold basis at *
  grind

end Talmud.ImportedStatus
