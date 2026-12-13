import VerifiedTalmud.Catalog

namespace Talmud.ServantHoldings
open Catalog
set_option autoImplicit false

def classes (h m c : Prop) := ((m ↔ h) ∧ (c ↔ h))

theorem same (h m c : Prop) (x : classes h m c) : (m ↔ c) ∧ ¬(m ∧ ¬c) := by
  unfold classes at *
  grind

theorem reverse (h m c : Prop) (x : classes h m c) : classes (¬h) (¬m) (¬c) ∧ ¬classes (¬h) m c := by
  unfold classes at *
  grind

end Talmud.ServantHoldings
