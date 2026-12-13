import VerifiedTalmud.Catalog

namespace Talmud.HandfulCompletion
open Catalog
set_option autoImplicit false

def complete (p : Person) (r v : Prop) := p=«rav-nachman-b-yaakov» ∧ (r ∧ v)

theorem distinguish (r v : Prop) : (complete «rav-nachman-b-yaakov» r v ∧ ¬complete «rav-nachman-b-yaakov» r False) ↔ r ∧ v := by
  unfold complete at *
  grind

theorem noSingleStep (r : Prop) (h : r) (q : Prop) : ¬((q ↔ complete «rav-nachman-b-yaakov» r True) ∧ (q ↔ complete «rav-nachman-b-yaakov» r False)) := by
  unfold complete at *
  grind

end Talmud.HandfulCompletion
