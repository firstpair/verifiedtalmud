import VerifiedTalmud.Catalog

namespace Talmud.EqualSharesOfFunds
open Catalog

/- SOURCE: Avodah Zarah 18a:16.
MODELING: Model Meir's proposed equal division of the dinars into two accounts, using whole coins and no residue. -/

def division (p : Person) (fund : Nat) (first : Nat) (second : Nat) := p=«rabbi-meir» ∧ fund=first+second ∧ first=second

theorem parityConstraint (fund : Nat) (first : Nat) (second : Nat) : division «rabbi-meir» fund first second → ∀ n : Nat, fund≠2*n+1 := by
  unfold division at *
  grind

theorem uniquenessAcrossAccounts (fund : Nat) (first : Nat) (second : Nat) : division «rabbi-meir» fund first second → ∀ a b : Nat, division «rabbi-meir» fund a b → a=first ∧ b=second := by
  unfold division at *
  grind

end Talmud.EqualSharesOfFunds
