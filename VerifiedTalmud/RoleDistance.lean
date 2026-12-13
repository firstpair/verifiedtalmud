import VerifiedTalmud.Catalog

namespace Talmud.RoleDistance
open Catalog
set_option autoImplicit false

def rank (p : Person) (c s : Prop) := p=«mar-ukva» ∧ ((c → ¬s) ∧ (¬c → s))

theorem switch (c s u : Prop) (h : rank «mar-ukva» c s) (k : rank «mar-ukva» (¬c) u) : (s ↔ ¬u) ∧ (s ∨ u) := by
  unfold rank at *
  grind

theorem evidence (c s : Prop) (h : rank «mar-ukva» c s) : (s → ¬c) ∧ (¬s → c) := by
  unfold rank at *
  grind

end Talmud.RoleDistance
