import VerifiedTalmud.Catalog

namespace Talmud.DesignatedPurpose
open Catalog
set_option autoImplicit false

def eligible (e d : Prop) := (e ∧ d)

theorem additional (e d : Prop) : (e ∧ ¬ eligible e d) ↔ e ∧ ¬d := by
  unfold eligible at *
  grind

theorem twoFilters (e d : Prop) (x : ¬ eligible e d) : (eligible True d ↔ d) ∧ (eligible e True ↔ e) ∧ ¬(eligible True d ∧ eligible e True) := by
  unfold eligible at *
  grind

end Talmud.DesignatedPurpose
