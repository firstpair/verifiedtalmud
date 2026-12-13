import VerifiedTalmud.Catalog

namespace Talmud.PressMoisture
open Catalog
set_option autoImplicit false

def cleansed (p : Person) (w r d : Prop) := p=«rav-ashi» ∧ (r ∧ (w → d))

theorem extra (r d : Prop) : (cleansed «rav-ashi» False r d ∧ ¬ cleansed «rav-ashi» True r d) ↔ r ∧ ¬d := by
  unfold cleansed at *
  grind

theorem remedy (w r : Prop) : (cleansed «rav-ashi» w r True ∧ ¬ cleansed «rav-ashi» w r False) ↔ w ∧ r := by
  unfold cleansed at *
  grind

end Talmud.PressMoisture
