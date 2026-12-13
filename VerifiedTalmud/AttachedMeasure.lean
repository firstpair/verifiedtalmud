import VerifiedTalmud.Catalog

namespace Talmud.AttachedMeasure
open Catalog

/- SOURCE: Zevachim 107b:24–25.
MODELING: Yohanan counts the attached bone toward an olive bulk. Lakish excludes it. Use shared units for the bulk outside, with all other conditions fixed. -/

def attachedMeasure (p : Person) (flesh : Nat) (bone : Nat) (olive : Nat) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (olive≤flesh+bone)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (olive≤flesh))

theorem contrast (flesh : Nat) (bone : Nat) (olive : Nat) : attachedMeasure «rabbi-yochanan-b-napacha» flesh bone olive ∧ ¬attachedMeasure «rabbi-shimon-b-lakish» flesh bone olive ↔ flesh<olive ∧ olive-flesh≤bone := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold attachedMeasure; grind

theorem intersection (flesh : Nat) (bone : Nat) (olive : Nat) : ¬attachedMeasure «rabbi-yochanan-b-napacha» flesh bone olive ∧ ¬attachedMeasure «rabbi-shimon-b-lakish» flesh bone olive ↔ bone<olive-flesh := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold attachedMeasure; grind

end Talmud.AttachedMeasure
