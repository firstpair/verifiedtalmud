import VerifiedTalmud.Catalog

namespace Talmud.GrassPurpose
open Catalog
set_option autoImplicit false

def uses (p : Person) (h m s : Prop) := p=«bar-kappara» ∧ ((m ↔ ¬h) ∧ ¬s)

theorem separation (h m s : Prop) (x : uses «bar-kappara» h m s) : (m ∧ ¬s ↔ ¬h) ∧ (h → ¬m) := by
  unfold uses at *
  grind

theorem intent (h m s : Prop) (x : uses «bar-kappara» h m s) : uses «bar-kappara» (¬h) (¬m) s ∧ ¬uses «bar-kappara» (¬h) m s := by
  unfold uses at *
  grind

end Talmud.GrassPurpose
