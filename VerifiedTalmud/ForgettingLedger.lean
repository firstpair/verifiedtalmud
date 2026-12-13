import VerifiedTalmud.Catalog

namespace Talmud.ForgettingLedger
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:5:2.
MODELING: The exchange prompted by Simeon son of Hillel ben Pazi uses one lapse against five. Compare the two answers, not the opening question as a ruling. -/

def question (p : Person) (his : Nat) (hers : Nat) := p=«rebbi-simeon-b-rebbi-hillel-b-pazi» ∧ his=1 ∧ hers=5

def separate (p : Person) (his : Nat) (hers : Nat) := p=«rabbi-yochanan-b-napacha» ∧ his+hers=6

def coupled (p : Person) (his : Nat) := p=«rabbi-shimon-b-lakish» ∧ his+his=2

theorem costDifference (his : Nat) (hers : Nat) : question «rebbi-simeon-b-rebbi-hillel-b-pazi» his hers → his+hers=his+his+4 := by
  unfold question at *
  grind

theorem jointCounts (his : Nat) (hers : Nat) : separate «rabbi-yochanan-b-napacha» his hers ∧ coupled «rabbi-shimon-b-lakish» his ↔ question «rebbi-simeon-b-rebbi-hillel-b-pazi» his hers := by
  unfold question separate coupled at *
  grind

end Talmud.ForgettingLedger
