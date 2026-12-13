import VerifiedTalmud.Catalog

namespace Talmud.OathReservation
open Catalog
set_option autoImplicit false

def reading (p : Person) (j c : Prop) := p=«rabbi-yudan» ∧ ((c ↔ j))

theorem disagreement (j d c : Prop) (h : reading «rabbi-yudan» j c) (k : j ↔ ¬d) : (c ↔ ¬d) ∧ ¬(c ↔ d) := by
  unfold reading at *
  grind

theorem invisible (j d : Prop) : (∃ c : Prop, reading «rabbi-yudan» j c ∧ (c ↔ d)) ↔ (j ↔ d) := by
  unfold reading at *
  constructor
  · grind
  · intro hyp
    exact ⟨j, by grind⟩

end Talmud.OathReservation
