import VerifiedTalmud.Catalog

namespace Talmud.NeedleReport
open Catalog
set_option autoImplicit false

def route (p : Person) (t i : Prop) := p=«rav-ashi» ∧ (t ∧ i)

theorem direction (t i : Prop) : (i ∧ ¬ route «rav-ashi» t i) ↔ i ∧ ¬t := by
  unfold route at *
  grind

theorem sensitivity (t : Prop) : (¬(route «rav-ashi» t True ↔ route «rav-ashi» t False)) ↔ t := by
  unfold route at *
  grind

end Talmud.NeedleReport
