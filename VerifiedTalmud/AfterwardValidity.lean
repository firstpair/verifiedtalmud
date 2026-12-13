import VerifiedTalmud.Catalog

namespace Talmud.AfterwardValidity
open Catalog
set_option autoImplicit false

def accepted (p : Person) (a t : Prop) := p=«rabbi-chiyya» ∧ (¬a ∨ t)

theorem contrast (a t : Prop) : (accepted «rabbi-chiyya» a t ∧ ¬ accepted «rabbi-chiyya» a False) ↔ a ∧ t := by
  unfold accepted at *
  grind

theorem reconcile (a : Prop) : (accepted «rabbi-chiyya» a False ↔ accepted «rabbi-chiyya» a True) ↔ ¬a := by
  unfold accepted at *
  grind

end Talmud.AfterwardValidity
