import VerifiedTalmud.Catalog

namespace Talmud.ProjectingThorns
open Catalog
set_option autoImplicit false

def agreement (p : Person) (o a b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (o → a ∧ b)

theorem restriction (o a b : Prop) (x : agreement «rabbi-yochanan-b-napacha» o a b) (h : ¬(a ↔ b)) : ¬o ∧ (a ↔ ¬b) := by
  unfold agreement at *
  grind

theorem scope (o : Prop) : (agreement «rabbi-yochanan-b-napacha» o True False ∧ agreement «rabbi-yochanan-b-napacha» o False True) ↔ ¬o := by
  unfold agreement at *
  grind

end Talmud.ProjectingThorns
