import VerifiedTalmud.Catalog

namespace Talmud.SuspendedHeave
open Catalog
set_option autoImplicit false

def together (p : Person) (suspended : Prop) :=
  (p = «rabbi-yehoshua-b-hananyah» ∧ suspended) ∨ p = «rabbi-meir»

theorem yose_distinction (s : Prop) :
    (together «rabbi-yehoshua-b-hananyah» s ↔ together «rabbi-eliezer-b-hyrcanus» s) ↔ ¬s := by
  simp [together, show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-meir» by decide, show «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» by decide,
    show «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-meir» by decide]

theorem overextension (s : Prop) :
    together «rabbi-meir» s ∧ ¬together «rabbi-yehoshua-b-hananyah» s ↔ ¬s := by
  simp [together, show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-meir» by decide]

end Talmud.SuspendedHeave
