import VerifiedTalmud.Catalog

namespace Talmud.JudicialFigures
open Catalog
set_option autoImplicit false

def teacher (p : Person) (t i : Prop) := p=«mar-zutra» ∧ t ∧ i

theorem scope (t i : Prop) (h : t) : ¬teacher «mar-zutra» t i ↔ ¬i := by
  unfold teacher at *
  grind

theorem contrast (t i : Prop) (h : teacher «mar-zutra» t i) : i ∧ ¬teacher «mar-zutra» False i ∧ ¬teacher «mar-zutra» t False := by
  unfold teacher at *
  grind

end Talmud.JudicialFigures
