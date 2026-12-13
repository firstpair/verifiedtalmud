import VerifiedTalmud.Catalog

namespace Talmud.PitcherDuration
open Catalog
set_option autoImplicit false

def permit (p : Person) (r c : Prop) := p=«rabi» ∧ (r ∨ c)

theorem brief (r c : Prop) : (permit «rabi» r c ∧ ¬ permit «rabi» False c) ↔ r ∧ ¬c := by
  unfold permit at *
  grind

theorem extended (r : Prop) : (permit «rabi» r True ∧ ¬ permit «rabi» r False) ↔ ¬r := by
  unfold permit at *
  grind

end Talmud.PitcherDuration
