import VerifiedTalmud.Catalog

namespace Talmud.SingularPredicates
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 9:1:10–11.
MODELING: Read the three titles as referring to one individual in both singular clauses, indexing referents rather than words. The imperial and professional analogies concern titles only. -/

def titles (first : Nat) (second : Nat) (third : Nat) := first=second ∧ second=third

def singular (first : Nat) (second : Nat) (third : Nat) (knower : Nat) (speaker : Nat) := (knower=first ∨ knower=second ∨ knower=third) ∧ (speaker=first ∨ speaker=second ∨ speaker=third)

theorem commonReferent (first : Nat) (second : Nat) (third : Nat) (knower : Nat) (speaker : Nat) : titles first second third → singular first second third knower speaker → knower=speaker := by
  unfold titles singular at *
  grind

theorem limitOfAgreement (first : Nat) (second : Nat) (third : Nat) : first≠second → singular first second third first first ∧ ¬titles first second third := by
  unfold titles singular at *
  grind

end Talmud.SingularPredicates
