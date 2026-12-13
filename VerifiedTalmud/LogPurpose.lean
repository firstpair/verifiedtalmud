import VerifiedTalmud.Catalog

namespace Talmud.LogPurpose
open Catalog
set_option autoImplicit false

def relief (s a : Prop) := (s ∧ ¬a)

theorem alternative (s a : Prop) : (s ∧ ¬relief s a) ↔ s ∧ a := by
  unfold relief at *
  grind

theorem reason (s a : Prop) (x : ¬relief s a) : (¬a → ¬s) ∧ (s → a) ∧ ¬relief False a := by
  unfold relief at *
  grind

end Talmud.LogPurpose
