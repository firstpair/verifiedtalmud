import VerifiedTalmud.Catalog

namespace Talmud.SowSeasons
open Catalog
set_option autoImplicit false

def seasons (a b : Prop) := (¬a ∧ b)

theorem change (a b : Prop) (h : seasons a b) : ¬(a ↔ b) ∧ ¬seasons b a := by
  unfold seasons at *
  grind

theorem fixed (s : Prop) : ¬seasons s s ∧ (seasons (¬s) s ∨ seasons s (¬s)) := by
  unfold seasons at *
  grind

end Talmud.SowSeasons
