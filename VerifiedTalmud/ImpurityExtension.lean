import VerifiedTalmud.Catalog

namespace Talmud.ImpurityExtension
open Catalog
set_option autoImplicit false

def intercalation (p : Person) (s a v : Prop) := p=«rava» ∧ ((a ↔ s) ∧ v)

theorem separate (a v : Prop) : (intercalation «rava» True a v ∨ intercalation «rava» False a v) ↔ v := by
  unfold intercalation at *
  grind

theorem prospective (s a v : Prop) (x : intercalation «rava» s a v) (q : ¬(a ↔ v)) : ¬s ∧ ¬a ∧ v := by
  unfold intercalation at *
  grind

end Talmud.ImpurityExtension
