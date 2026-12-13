import VerifiedTalmud.Catalog

namespace Talmud.SurvivorDisputedShare
open Catalog

/- SOURCE: Bekhorot 18b:14.
MODELING: For the single survivor under disputed title, assume an even value and no proof by the claimant. Compare Tarfon's split with Akiva's burden on the claimant, leaving the gift dispute separate. -/

def division (p : Person) (half : Nat) (claim : Nat) (held : Nat) := p=«rabbi-tarfon» ∧ held=2*half ∧ claim=half

def burden (p : Person) (claim : Nat) := p=Person.akiva ∧ claim=0

theorem whereVerdictsCoincide (half : Nat) (claim : Nat) (held : Nat) : division «rabbi-tarfon» half claim held → (burden Person.akiva claim ↔ held=0) := by
  unfold division burden at *
  grind

theorem equalResidues (half : Nat) (claim : Nat) (held : Nat) : division «rabbi-tarfon» half claim held → 0<held → held-claim=claim ∧ claim<held ∧ burden Person.akiva 0 := by
  unfold division burden at *
  grind

end Talmud.SurvivorDisputedShare
