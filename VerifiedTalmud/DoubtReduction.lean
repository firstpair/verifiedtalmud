import VerifiedTalmud.Catalog

namespace Talmud.DoubtReduction
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 4:6:6.
MODELING: Treat the initial two doubts as distinct objections that may be eliminated separately. Compare Mani’s count with the Caesarean report in Yose’s name. Do not infer a practical conclusion. -/

def count (objections : Nat) (removed : Nat) (leftOver : Nat) := objections=2 ∧ removed+leftOver=objections

def caesarea (p : Person) (leftOver : Nat) := p=«rabbi-yose-b-chanina» ∧ leftOver=0

theorem fullElimination (objections : Nat) (removed : Nat) (leftOver : Nat) : count objections removed leftOver → (caesarea «rabbi-yose-b-chanina» leftOver ↔ removed=2) := by
  unfold count caesarea at *
  grind

theorem oneDoubt (objections : Nat) (removed : Nat) (leftOver : Nat) : count objections removed leftOver → leftOver=1 → removed=1 ∧ ¬caesarea «rabbi-yose-b-chanina» leftOver := by
  unfold count caesarea at *
  grind

end Talmud.DoubtReduction
