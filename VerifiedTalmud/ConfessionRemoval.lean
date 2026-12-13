import VerifiedTalmud.Catalog

namespace Talmud.ConfessionRemoval
open Catalog
set_option autoImplicit false

def duties (p : Person) (c d e : Prop) := p=«yochanan-the-high-priest» ∧ (¬d ∧ (e ↔ c))

theorem separate (c d e : Prop) (a : duties «yochanan-the-high-priest» c d e) : ((e ∧ ¬d) ↔ c) ∧ (e → ¬(d ↔ e)) := by
  unfold duties at *
  grind

theorem identify (a c e : Prop) (x : duties «yochanan-the-high-priest» a False e) (y : duties «yochanan-the-high-priest» c False (¬e)) : (a ↔ ¬c) ∧ ¬(a ↔ c) := by
  unfold duties at *
  grind

end Talmud.ConfessionRemoval
