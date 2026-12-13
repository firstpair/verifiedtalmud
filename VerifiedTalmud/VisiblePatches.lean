import VerifiedTalmud.Catalog

namespace Talmud.VisiblePatches
open Catalog
set_option autoImplicit false

def patch (p : Person) (d u o s : Prop) := p=«rabbi-chiyya-b-abba» ∧ (d ∧ u ∧ o ∧ s)

theorem reconcile (d u o s : Prop) (x : d) (y : u) (z : ¬patch «rabbi-chiyya-b-abba» d u o s) : ¬o ∨ ¬s := by
  unfold patch at *
  grind

theorem weather (d u o s : Prop) : (patch «rabbi-chiyya-b-abba» d u o True ∧ ¬patch «rabbi-chiyya-b-abba» d u o s) ↔ d ∧ u ∧ o ∧ ¬s := by
  unfold patch at *
  grind

end Talmud.VisiblePatches
