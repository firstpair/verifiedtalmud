import VerifiedTalmud.Catalog

namespace Talmud.ContextualInvitation
open Catalog
set_option autoImplicit false

def scope (i b : Prop) := (i ∧ b)

theorem independence (i j b : Prop) (h : b) : ((scope i b ↔ scope j b) ↔ (i ↔ j)) := by
  unfold scope at *
  grind

theorem counterexample (i b : Prop) (h : b) (x : ¬ scope i b) : ¬i ∧ scope (¬i) b ∧ ¬ scope i (¬b) := by
  unfold scope at *
  grind

end Talmud.ContextualInvitation
