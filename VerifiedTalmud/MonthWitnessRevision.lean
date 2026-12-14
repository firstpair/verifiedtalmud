import VerifiedTalmud.Catalog

namespace Talmud.MonthWitnessRevision
open Catalog
set_option autoImplicit false

def travel (p : Person) (w t n : Prop) := p=«rabban-yochanan-b-zakkai» ∧ (w ∧ (t ∨ n))

theorem removed (w n : Prop) : (travel «rabban-yochanan-b-zakkai» w True n ∧ ¬travel «rabban-yochanan-b-zakkai» w False n) ↔ w ∧ ¬n := by
  unfold travel at *
  grind

theorem invariant (w n : Prop) : (travel «rabban-yochanan-b-zakkai» w True n ↔ travel «rabban-yochanan-b-zakkai» w False n) ↔ (w → n) := by
  unfold travel at *
  grind

end Talmud.MonthWitnessRevision
