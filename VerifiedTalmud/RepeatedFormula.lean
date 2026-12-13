import VerifiedTalmud.Catalog

namespace Talmud.RepeatedFormula
open Catalog

/- SOURCE: Kiddushin 46a:6.
MODELING: Rabba attributes separate treatment to Shimon’s rule requiring an utterance per item. Assume each counts at most once and every formula is attached to a different item. -/

def enough (p : Person) (items : Nat) (formulas : Nat) := p=«shimon-bar-yochai» ∧ items≤formulas

def allocation (items : Nat) (formulas : Nat) := formulas≤items

theorem oneFormula (items : Nat) : 2≤items → ¬enough «shimon-bar-yochai» items 1 := by
  unfold enough at *
  grind

theorem omissionTest (items : Nat) (formulas : Nat) : allocation items formulas → ¬enough «shimon-bar-yochai» items formulas → (enough «shimon-bar-yochai» items (formulas+1) ↔ items-formulas=1) := by
  unfold enough allocation at *
  grind

end Talmud.RepeatedFormula
