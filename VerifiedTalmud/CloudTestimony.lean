import VerifiedTalmud.Catalog

namespace Talmud.CloudTestimony
open Catalog
set_option autoImplicit false

def observation (p : Person) (d r w : Prop) := p=«rabbi-chiyya-b-abba» ∧ ((d → w) ∧ (r → ¬w))

theorem opposite (d r w : Prop) (x : observation «rabbi-chiyya-b-abba» d r w) (y : d) : w ∧ ¬r := by
  unfold observation at *
  grind

theorem indeterminate (d r : Prop) : (observation «rabbi-chiyya-b-abba» d r True ∧ observation «rabbi-chiyya-b-abba» d r False) ↔ ¬d ∧ ¬r := by
  unfold observation at *
  grind

end Talmud.CloudTestimony
