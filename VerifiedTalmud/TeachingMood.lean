import VerifiedTalmud.Catalog

namespace Talmud.TeachingMood
open Catalog
set_option autoImplicit false

def phase (p : Person) (b j : Prop) := p=«rabbah-b-nachmani» ∧ ((j ↔ b))

theorem transition (b j k : Prop) (h : phase «rabbah-b-nachmani» b j) (x : phase «rabbah-b-nachmani» (¬b) k) : (k ↔ ¬j) ∧ ¬(j ∧ k) := by
  unfold phase at *
  grind

theorem contrast (b j t : Prop) (h : phase «rabbah-b-nachmani» b j) : ((j ↔ t) ↔ (b ↔ t)) := by
  unfold phase at *
  grind

end Talmud.TeachingMood
