import VerifiedTalmud.Catalog

namespace Talmud.JudgeAnalogy
open Catalog
set_option autoImplicit false

def image (p : Person) (u s : Prop) := p=«rabbi-shimon-b-lakish» ∧ u ∨ p=«rav-ashi» ∧ u ∧ s

theorem narrow (u s : Prop) : (image «rabbi-shimon-b-lakish» u s ∧ ¬image «rav-ashi» u s) ↔ u ∧ ¬s := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rav-ashi» := by decide
  unfold image at *
  grind

theorem included (u s : Prop) (h : image «rav-ashi» u s) : image «rabbi-shimon-b-lakish» u s ∧ ¬image «rav-ashi» u (¬s) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rav-ashi» := by decide
  unfold image at *
  grind

end Talmud.JudgeAnalogy
