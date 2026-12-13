import VerifiedTalmud.Catalog

namespace Talmud.IntendedWitnesses
open Catalog
set_option autoImplicit false

def eligible (q d t : Prop) := q ∧ d ∧ t

theorem failure (q d t : Prop) (a : d) (h : q ∨ t) : ¬eligible q d t ↔ (q ↔ ¬t) := by
  unfold eligible at *
  grind

theorem complement (q d t : Prop) : eligible q d True ∧ eligible True d t ↔ eligible q d t := by
  unfold eligible at *
  grind

end Talmud.IntendedWitnesses
