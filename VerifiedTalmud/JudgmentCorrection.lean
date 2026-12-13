import VerifiedTalmud.Catalog

namespace Talmud.JudgmentCorrection
open Catalog
set_option autoImplicit false

def returns (p : Person) (s d : Prop) := p=«rav-sheshet» ∧ s ∧ ¬d

theorem authority (s d : Prop) : s ∧ ¬returns «rav-sheshet» s d ↔ s ∧ d := by
  unfold returns at *
  grind

theorem contrast (s d : Prop) (a : ¬(s ↔ d)) : (returns «rav-sheshet» s d ↔ s) ∧ (¬returns «rav-sheshet» s d ↔ d) := by
  unfold returns at *
  grind

end Talmud.JudgmentCorrection
