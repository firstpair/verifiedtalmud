import VerifiedTalmud.Catalog

namespace Talmud.EntryDeadlines
open Catalog

/- SOURCE: Pesachim 93b:15–17.
MODELING: Compare Ulla and Rav Yehuda for an otherwise eligible traveler. Use the first achievable entry time and treat arrival at a deadline as timely. Do not extend the comparison to ritual impurity. -/

def early (p : Person) (arrival : Nat) (service : Nat) := p=«ulla» ∧ service<arrival

def late (p : Person) (arrival : Nat) (meal : Nat) := p=«rav-yehudah-b-yechezkel» ∧ meal<arrival

theorem onlyIntervalInDispute (arrival : Nat) (service : Nat) (meal : Nat) : service≤meal → (¬(early «ulla» arrival service ↔ late «rav-yehudah-b-yechezkel» arrival meal) ↔ service<arrival ∧ arrival≤meal) := by
  unfold early late at *
  grind

theorem slackMatters (service : Nat) (meal : Nat) : service<meal → early «ulla» meal service ∧ ¬late «rav-yehudah-b-yechezkel» meal meal := by
  unfold early late at *
  grind

end Talmud.EntryDeadlines
