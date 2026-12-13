import VerifiedTalmud.Catalog

namespace Talmud.AgeClassification
open Catalog
set_option autoImplicit false

def eligible (e r : Prop) := (e ∧ ¬r)

theorem threshold (e r : Prop) : (¬eligible e r ∧ e) ↔ e ∧ r := by
  unfold eligible at *
  grind

theorem comparison (e r f : Prop) (h : eligible e r) (x : ¬eligible f r) : e ∧ ¬f ∧ ¬r := by
  unfold eligible at *
  grind

end Talmud.AgeClassification
