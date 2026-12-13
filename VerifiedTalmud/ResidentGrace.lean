import VerifiedTalmud.Catalog

namespace Talmud.ResidentGrace
open Catalog
set_option autoImplicit false

def grace (p : Person) (g w a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (g ∧ ¬w ∧ ¬a)

theorem complaint (g w a : Prop) (h : grace «rabbi-yochanan-b-napacha» g w a) : ¬(g → w ∨ a) ∧ ¬((¬w ∧ ¬a) → ¬g) := by
  unfold grace at *
  grind

theorem broaden (g w a : Prop) (r : Prop) (h : grace «rabbi-yochanan-b-napacha» g w a) (x : g → w ∨ a ∨ r) : r ∧ ¬(r → w) := by
  unfold grace at *
  grind

end Talmud.ResidentGrace
