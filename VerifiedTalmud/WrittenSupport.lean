import VerifiedTalmud.Catalog

namespace Talmud.WrittenSupport
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 12:2:2.
MODELING: Compare the effects of recording a settlement condition. Count free assets first. Lakish adds recourse to encumbered property whereas Yohanan treats the text as reinforcement only. -/

def full (p : Person) (claim : Nat) (free : Nat) (tied : Nat) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (claim≤free)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (claim≤free+tied))

theorem contrast (claim : Nat) (free : Nat) (tied : Nat) : full «rabbi-shimon-b-lakish» claim free tied ∧ ¬full «rabbi-yochanan-b-napacha» claim free tied ↔ 0<claim-free ∧ claim-free≤tied := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold full; grind

theorem intersection (claim : Nat) (free : Nat) (tied : Nat) : ¬full «rabbi-yochanan-b-napacha» claim free tied ∧ ¬full «rabbi-shimon-b-lakish» claim free tied ↔ free+tied<claim := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold full; grind

end Talmud.WrittenSupport
