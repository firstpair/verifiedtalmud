import VerifiedTalmud.Catalog

namespace Talmud.HistoricalSurvival
open Catalog
set_option autoImplicit false

def houses (p : Person) (b s h : Prop) := p=«rabbi-shimon-b-elazar» ∧ (s ∧ (h ↔ b))

theorem split (b s h : Prop) (x : houses «rabbi-shimon-b-elazar» b s h) : (¬(s ↔ h) ↔ ¬b) ∧ (h → s) := by
  unfold houses at *
  grind

theorem joint (b : Prop) : (houses «rabbi-shimon-b-elazar» b True True ↔ b) ∧ (houses «rabbi-shimon-b-elazar» b True False ↔ ¬b) := by
  unfold houses at *
  grind

end Talmud.HistoricalSurvival
