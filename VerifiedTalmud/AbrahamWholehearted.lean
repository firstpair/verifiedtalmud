import VerifiedTalmud.Catalog

namespace Talmud.AbrahamWholehearted
open Catalog
set_option autoImplicit false

def necessity (p : Person) (d h c : Prop) := p=«rabi» ∧ (d ∧ (h → c))

theorem earlier (d h c : Prop) (x : necessity «rabi» d h c) (a : ¬c) : ¬h ∧ ¬(d → h) := by
  unfold necessity at *
  grind

theorem converse (d c : Prop) : (necessity «rabi» d False c ∧ necessity «rabi» d True c) ↔ d ∧ c := by
  unfold necessity at *
  grind

end Talmud.AbrahamWholehearted
