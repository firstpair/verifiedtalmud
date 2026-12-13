import VerifiedTalmud.Catalog

namespace Talmud.WorkerProximity
open Catalog
set_option autoImplicit false

def objection (p : Person) (work teach defend : Prop) :=
  p = «rabbi-meir» ∧ (work ∨ teach ∨ defend)

theorem distance (t d : Prop) :
    (objection «rabbi-meir» True t d ∧ ¬objection «rabbi-meir» False t d) ↔ ¬t ∧ ¬d := by
  unfold objection at *
  grind

theorem remaining (t d : Prop) :
    (objection «rabbi-meir» False t d ∧ ¬objection «rabbi-meir» False False d) ↔ t ∧ ¬d := by
  unfold objection at *
  grind

end Talmud.WorkerProximity
