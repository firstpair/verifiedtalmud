import VerifiedTalmud.Catalog

namespace Talmud.FinalJudgmentStatus
open Catalog
set_option autoImplicit false

def restriction (p : Person) (c r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (r ↔ c)

theorem difference (c f r : Prop) (x : restriction «rabbi-yochanan-b-napacha» c r) : (r ∧ ¬(c ∧ f)) ↔ c ∧ ¬f := by
  unfold restriction at *
  grind

theorem infer (c f : Prop) (x : restriction «rabbi-yochanan-b-napacha» c (c ∧ f)) : (c → f) ∧ (¬f → ¬c) ∧ restriction «rabbi-yochanan-b-napacha» c (c ∨ (c ∧ f)) := by
  unfold restriction at *
  grind

end Talmud.FinalJudgmentStatus
