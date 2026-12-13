import VerifiedTalmud.Catalog

namespace Talmud.SpouseParity
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 3:6:8.
MODELING: Yohanan’s two directions of spousal equivalence. Each status denotes exclusion as a relative for testimony. -/

def transfer (p : Person) (stepson : Prop) (wife : Prop) (stepdaughter : Prop) (husband : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (stepson ↔ wife) ∧ (stepdaughter ↔ husband)

theorem sharedResult (stepson : Prop) (wife : Prop) (stepdaughter : Prop) (husband : Prop) : transfer «rabbi-yochanan-b-napacha» stepson wife stepdaughter husband → ((stepson ↔ stepdaughter) ↔ (wife ↔ husband)) := by
  unfold transfer at *
  grind

theorem differenceTrace (stepson : Prop) (wife : Prop) (stepdaughter : Prop) (husband : Prop) : transfer «rabbi-yochanan-b-napacha» stepson wife stepdaughter husband → wife → ¬husband → stepson ∧ ¬stepdaughter := by
  unfold transfer at *
  grind

end Talmud.SpouseParity
