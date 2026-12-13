import VerifiedTalmud.Catalog

namespace Talmud.DoughHistory
open Catalog
set_option autoImplicit false

def portion (p : Person) (a b : Prop) := p=«rebbi-abun-b-rebbi-hiyya» ∧ ((¬a ∧ ¬b) ∨ (a ∧ ¬b))

theorem joint (a b : Prop) : (portion «rebbi-abun-b-rebbi-hiyya» a b ∧ portion «rebbi-abun-b-rebbi-hiyya» b a) ↔ ¬a ∧ ¬b := by
  unfold portion at *
  grind

theorem mixed (a b : Prop) : (portion «rebbi-abun-b-rebbi-hiyya» a b ↔ ¬portion «rebbi-abun-b-rebbi-hiyya» b a) ↔ (a ↔ ¬b) := by
  unfold portion at *
  grind

end Talmud.DoughHistory
