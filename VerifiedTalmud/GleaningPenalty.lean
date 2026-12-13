import VerifiedTalmud.Catalog

namespace Talmud.GleaningPenalty
open Catalog
set_option autoImplicit false

def fine (p : Person) (d e g : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((d → g) ∧ (e → g) ∧ (e → ¬d))

theorem alternative (d e g : Prop) (h : fine «rabbi-shimon-b-lakish» d e g) (x : e) : g ∧ ¬d := by
  unfold fine at *
  grind

theorem nonunique (d : Prop) : fine «rabbi-shimon-b-lakish» d (¬d) True ∧ ¬fine «rabbi-shimon-b-lakish» d (¬d) False := by
  unfold fine at *
  grind

end Talmud.GleaningPenalty
