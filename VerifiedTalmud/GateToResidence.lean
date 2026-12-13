import VerifiedTalmud.Catalog

namespace Talmud.GateToResidence
open Catalog
set_option autoImplicit false

def route (p : Person) (d r : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (d ∨ r)

theorem force (d r : Prop) (x : route «rebbi-yose-b-rebbu-abun» d r) (h : ¬d) : r ∧ ¬(r → d) := by
  unfold route at *
  grind

theorem parallel (d e r : Prop) (a : ¬d) (b : ¬e) : (route «rebbi-yose-b-rebbu-abun» d r ↔ route «rebbi-yose-b-rebbu-abun» e r) ∧ (¬ route «rebbi-yose-b-rebbu-abun» e r → ¬r) := by
  unfold route at *
  grind

end Talmud.GateToResidence
