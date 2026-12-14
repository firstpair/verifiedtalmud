import VerifiedTalmud.Catalog

namespace Talmud.TwoBlemishNames
open Catalog
set_option autoImplicit false

def evidence (s n : Prop) := (s ∨ n)

theorem distinction (s n : Prop) : (evidence s n ∧ ¬(s ↔ n)) ↔ (s ∧ ¬n ∨ n ∧ ¬s) := by
  unfold evidence at *
  grind

theorem negative (s n : Prop) (h : ¬evidence s n) : (s ↔ n) ∧ ¬s ∧ ¬n := by
  unfold evidence at *
  grind

end Talmud.TwoBlemishNames
