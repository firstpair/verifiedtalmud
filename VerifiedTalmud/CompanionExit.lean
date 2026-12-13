import VerifiedTalmud.Catalog

namespace Talmud.CompanionExit
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 5:2:7.
MODELING: Index the forty reported annual episodes from one. This models Simeon’s account of the companion only and does not identify the figure or validate a prediction. -/

def entered (p : Person) (y : Nat) := p=«shimon-hatzaddik» ∧ 1≤y ∧ y≤40
def left (p : Person) (y : Nat) := entered p y ∧ y<40

theorem lastYear (y : Nat) : entered «shimon-hatzaddik» y ∧ ¬left «shimon-hatzaddik» y ↔ y=40 := by
  unfold left entered; grind

theorem span (a k : Nat) (h : left «shimon-hatzaddik» a) : entered «shimon-hatzaddik» (a+k) ∧ ¬left «shimon-hatzaddik» (a+k) ↔ k=40-a := by
  unfold left entered at *; grind

end Talmud.CompanionExit
