import VerifiedTalmud.Catalog

namespace Talmud.DemaiDealer
open Catalog
set_option autoImplicit false

def permit (p : Person) (w _b : Prop) := p=«rabbi-meir» ∧ w

theorem difference (b : Prop) : permit «rabbi-meir» True b ∧ ¬permit «rabbi-meir» False b ∧ ¬permit «rabbi-meir» False (¬b) := by
  unfold permit at *
  grind

theorem pair (w b v c : Prop) : (permit «rabbi-meir» w b ↔ permit «rabbi-meir» v c) ↔ (w ↔ v) := by
  unfold permit at *
  grind

end Talmud.DemaiDealer
