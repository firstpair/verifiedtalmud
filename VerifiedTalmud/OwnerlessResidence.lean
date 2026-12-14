import VerifiedTalmud.Catalog

namespace Talmud.OwnerlessResidence
open Catalog
set_option autoImplicit false

def status (p : Person) (o s h : Prop) := p=«rabbi-yohanan-b-nuri» ∧ ((¬o → s) ∧ (s → h))

theorem ownerless (o s h : Prop) (x : status «rabbi-yohanan-b-nuri» o s h) (y : ¬o) : h ∧ ¬(s → o) := by
  unfold status at *
  grind

theorem contrast : status «rabbi-yohanan-b-nuri» False True True ∧ status «rabbi-yohanan-b-nuri» True True True := by
  unfold status at *
  grind

end Talmud.OwnerlessResidence
