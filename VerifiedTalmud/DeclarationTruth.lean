import VerifiedTalmud.Catalog

namespace Talmud.DeclarationTruth
open Catalog
set_option autoImplicit false

def truthful (p : Person) (s d : Prop) := p=«rabbi-ila-jerusalem» ∧ (d → s)

theorem separation (s t : Prop) (x : truthful «rabbi-ila-jerusalem» s True) (y : ¬t) : s ∧ ¬truthful «rabbi-ila-jerusalem» t True := by
  unfold truthful at *
  grind

theorem selective (s t : Prop) : (truthful «rabbi-ila-jerusalem» s s ∧ truthful «rabbi-ila-jerusalem» t t) ∧ ((truthful «rabbi-ila-jerusalem» s True ∧ truthful «rabbi-ila-jerusalem» t True) ↔ s ∧ t) := by
  unfold truthful at *
  grind

end Talmud.DeclarationTruth
