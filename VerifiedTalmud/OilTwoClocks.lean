import VerifiedTalmud.Catalog

namespace Talmud.OilTwoClocks
open Catalog
set_option autoImplicit false

def stages (p : Person) (b s e : Prop) := p=«rabi» ∧ ((s → b) ∧ (e → s))

theorem interval (b s e : Prop) (x : stages «rabi» b s e) (h : b ∧ ¬s) : ¬e ∧ ¬(b → s) := by
  unfold stages at *
  grind

theorem separate (b : Prop) : (stages «rabi» b True False ∧ stages «rabi» b True True) ↔ b := by
  unfold stages at *
  grind

end Talmud.OilTwoClocks
