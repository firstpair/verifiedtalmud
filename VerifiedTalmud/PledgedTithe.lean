import VerifiedTalmud.Catalog

namespace Talmud.PledgedTithe
open Catalog
set_option autoImplicit false

def practice (p : Person) (m d g r a : Prop) := p=«rabbi-ila-jerusalem» ∧ ((g ↔ m ∧ d) ∧ (r ↔ m ∨ d) ∧ (a ↔ m))

theorem division (m d g r a : Prop) (x : practice «rabbi-ila-jerusalem» m d g r a) : (g → a) ∧ (a → r) ∧ (r ∧ ¬g ↔ (m ↔ ¬d)) := by
  unfold practice at *
  grind

theorem identification (m d g r a : Prop) (x : practice «rabbi-ila-jerusalem» m d g r a) : (a ∧ ¬g ↔ m ∧ ¬d) ∧ (r ∧ ¬a ↔ ¬m ∧ d) := by
  unfold practice at *
  grind

end Talmud.PledgedTithe
