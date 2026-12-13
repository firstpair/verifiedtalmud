import VerifiedTalmud.Catalog

namespace Talmud.ComparativeOffering
open Catalog
set_option autoImplicit false

def ordinance (a b d : Prop) := ((a ↔ ¬b) ∧ (d → ¬b))

theorem resolve (a b d : Prop) (x : ordinance a b d) (y : d) : a ∧ ¬b := by
  unfold ordinance at *
  grind

theorem missing (a : Prop) : ordinance a (¬a) False ∧ ¬ ordinance a a False := by
  unfold ordinance at *
  grind

end Talmud.ComparativeOffering
