import VerifiedTalmud.Catalog

namespace Talmud.PotReports
open Catalog
set_option autoImplicit false

def returnPot (p : Person) (h i r : Prop) := p=«abaye» ∧ ((r ↔ h ∧ i))

theorem ground (h i r : Prop) (x : returnPot «abaye» h i r) : (i ∧ ¬r ↔ i ∧ ¬h) ∧ (h ∧ ¬r ↔ h ∧ ¬i) := by
  unfold returnPot at *
  grind

theorem swap (h i r : Prop) (x : returnPot «abaye» h i r) : (returnPot «abaye» (¬h) (¬i) r ↔ ¬(h ↔ i)) := by
  unfold returnPot at *
  grind

end Talmud.PotReports
