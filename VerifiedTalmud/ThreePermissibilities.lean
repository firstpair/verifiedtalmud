import VerifiedTalmud.Catalog

namespace Talmud.ThreePermissibilities
open Catalog
set_option autoImplicit false

def accepted (p : Person) (i : Nat) := p=«rabbi-yose-b-yehudah» ∧ i=1 ∨ p=«rabbi-hanina-b-antigonos» ∧ (i=1 ∨ i=2)

theorem strict (i : Nat) : (accepted «rabbi-hanina-b-antigonos» i ∧ ¬ accepted «rabbi-yose-b-yehudah» i) ↔ i=2 := by
  have distinct : «rabbi-yose-b-yehudah» ≠ «rabbi-hanina-b-antigonos» := by decide
  unfold accepted at *
  grind

theorem inheritance (i : Nat) (x : accepted «rabbi-yose-b-yehudah» i) : accepted «rabbi-hanina-b-antigonos» i ∧ accepted «rabbi-hanina-b-antigonos» (i+1) ∧ ¬ accepted «rabbi-yose-b-yehudah» (i+1) := by
  have distinct : «rabbi-yose-b-yehudah» ≠ «rabbi-hanina-b-antigonos» := by decide
  unfold accepted at *
  grind

end Talmud.ThreePermissibilities
