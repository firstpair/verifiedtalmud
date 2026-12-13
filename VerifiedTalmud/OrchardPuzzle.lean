import VerifiedTalmud.Catalog

namespace Talmud.OrchardPuzzle
open Catalog
set_option autoImplicit false

def predict (o m a g : Prop) := ((o ↔ a) ∧ (m ↔ a) ∧ ¬g)

theorem remaining (o m a g : Prop) (x : predict o m a g) (h : o) : m ∧ ¬g := by
  unfold predict at *
  grind

theorem scope : ¬(∃ a, predict True False a False) ∧ predict True True True False := by
  unfold predict at *
  grind

end Talmud.OrchardPuzzle
