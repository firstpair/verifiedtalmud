import VerifiedTalmud.Catalog

namespace Talmud.BlessingHands
open Catalog
set_option autoImplicit false

def order (c r : Prop) := (c ∧ r ∨ ¬c ∧ ¬r)

theorem alignment (c r : Prop) (x : order c r) : (r ↔ c) ∧ ¬ order c (¬r) := by
  unfold order at *
  grind

theorem switch (c r : Prop) (x : order c r) : order (¬c) (¬r) ∧ ¬ order (¬c) r := by
  unfold order at *
  grind

end Talmud.BlessingHands
