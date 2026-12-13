import VerifiedTalmud.Catalog

namespace Talmud.LoavesOrder
open Catalog
set_option autoImplicit false

def allowed (p : Person) (s o l : Nat) (r : Prop) := p=«rami-b-hama» ∧ (s<o ∧ s<l ∧ (o<l ∨ r))

theorem reverse (s o l : Nat) (x : l≠o) : (allowed «rami-b-hama» s o l True ∧ ¬allowed «rami-b-hama» s o l False) ↔ s<l ∧ l<o := by
  unfold allowed at *
  grind

theorem next (s o l m : Nat) (h : allowed «rami-b-hama» s o l True) (k : o<m) : allowed «rami-b-hama» s o m False ∧ allowed «rami-b-hama» s o m True := by
  unfold allowed at *
  grind

end Talmud.LoavesOrder
