import VerifiedTalmud.Catalog

namespace Talmud.PrayerProximity
open Catalog
set_option autoImplicit false

def bed (p : Person) (s t b w : Prop) := p=«abba-binyamin» ∧ ((s ∨ t) ∧ (s → b) ∧ (w → ¬b))

theorem temporal (s t b : Prop) (x : bed «abba-binyamin» s t b True) : t ∧ ¬s ∧ ¬b := by
  unfold bed at *
  grind

theorem scope (b w : Prop) : (bed «abba-binyamin» True False b w ↔ b ∧ ¬w) ∧ bed «abba-binyamin» False True False w := by
  unfold bed at *
  grind

end Talmud.PrayerProximity
