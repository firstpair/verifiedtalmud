import VerifiedTalmud.Catalog

namespace Talmud.LaborAndInsight
open Catalog
set_option autoImplicit false

def advice (p : Person) (e f b : Prop) := p=«rabbi-yitzhak» ∧ ((e ∧ f → b) ∧ ((e ∧ ¬f ∨ ¬e ∧ f) → ¬b))

theorem agreement (e f b : Prop) (h : advice «rabbi-yitzhak» e f b) (k : e ∨ f) : (b ↔ e ∧ f) ∧ (¬b ↔ e≠f) := by
  unfold advice at *
  grind

theorem omission (e f : Prop) : (advice «rabbi-yitzhak» e f True ∧ advice «rabbi-yitzhak» e f False ↔ ¬e ∧ ¬f) := by
  unfold advice at *
  grind

end Talmud.LaborAndInsight
