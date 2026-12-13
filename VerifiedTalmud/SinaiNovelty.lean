import VerifiedTalmud.Catalog

namespace Talmud.SinaiNovelty
open Catalog
set_option autoImplicit false

def teaching (p : Person) (c d u : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ((c → d) ∧ (d → u))

theorem prior (c d u : Prop) (x : teaching «rabbi-yehoshua-b-levi» c d u) : (c → u) ∧ (¬u → ¬c) := by
  unfold teaching at *
  grind

theorem limit (c u : Prop) : (teaching «rabbi-yehoshua-b-levi» c True u ∨ teaching «rabbi-yehoshua-b-levi» c False u) ↔ (c → u) := by
  unfold teaching at *
  grind

end Talmud.SinaiNovelty
