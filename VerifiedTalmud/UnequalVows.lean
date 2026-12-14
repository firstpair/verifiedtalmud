import VerifiedTalmud.Catalog

namespace Talmud.UnequalVows
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 4:6:7.
MODELING: Compare the open cases with equality on two axes, using counts of periods and agreement of purity status. No answer about transfers is assumed. -/

def countOnly (father : Nat) (son : Nat) := father=son

def joint (father : Nat) (son : Nat) (samePurity : Prop) := father=son ∧ samePurity

theorem independentDifferences  : ¬countOnly 1 2 ∧ countOnly 1 1 ∧ ¬joint 1 1 False := by
  unfold countOnly joint at *
  grind

theorem limitOfAdjustment (father : Nat) (son : Nat) (samePurity : Prop) : (∃ n : Nat, joint (father+n) son samePurity) ↔ father≤son ∧ samePurity := by
  unfold joint
  constructor
  · grind
  · intro h
    exact ⟨son-father, by grind⟩

end Talmud.UnequalVows
