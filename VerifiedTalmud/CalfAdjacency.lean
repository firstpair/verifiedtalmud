import VerifiedTalmud.Catalog

namespace Talmud.CalfAdjacency
open Catalog
set_option autoImplicit false

def counts (p : Person) (g b : Prop) := p=«rav-pappa» ∧ g ∨ p=«rav-ashi» ∧ (g ∨ b)

theorem objection (g b : Prop) : (counts «rav-ashi» g b ∧ ¬counts «rav-pappa» g b) ↔ ¬g ∧ b := by
  have distinct : «rav-pappa» ≠ «rav-ashi» := by decide
  unfold counts at *
  grind

theorem recover (g b : Prop) (h : counts «rav-ashi» g b) (t : ¬b) : g ∧ counts «rav-pappa» g b := by
  have distinct : «rav-pappa» ≠ «rav-ashi» := by decide
  unfold counts at *
  grind

end Talmud.CalfAdjacency
