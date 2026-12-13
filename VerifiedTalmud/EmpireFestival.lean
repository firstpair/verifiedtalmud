import VerifiedTalmud.Catalog

namespace Talmud.EmpireFestival
open Catalog
set_option autoImplicit false

def observance (p : Person) (c d _b : Prop) := p=«rabbi-meir» ∧ (c ∨ d)

theorem split (c d b : Prop) : (observance «rabbi-meir» c d b ∧ ¬(c ∨ d ∧ b)) ↔ ¬c ∧ d ∧ ¬b := by
  unfold observance at *
  grind

theorem shared (c d b : Prop) (h : d) : ((observance «rabbi-meir» c d b ↔ (c ∨ d ∧ b)) ↔ c ∨ b) ∧ observance «rabbi-meir» c d False := by
  unfold observance at *
  grind

end Talmud.EmpireFestival
