import VerifiedTalmud.Catalog

namespace Talmud.OilScope
open Catalog
set_option autoImplicit false

def scope (p : Person) (c l : Prop) := p=«daniel» ∧ (c ∨ l)

theorem field (c : Prop) : (scope «daniel» c True ∧ ¬scope «daniel» c False) ↔ ¬c := by
  unfold scope at *
  grind

theorem evidence (l : Prop) : (scope «daniel» True l ∧ scope «daniel» False l) ↔ l := by
  unfold scope at *
  grind

end Talmud.OilScope
