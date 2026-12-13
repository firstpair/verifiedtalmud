import VerifiedTalmud.Catalog

namespace Talmud.SeparatedActors
open Catalog

/- SOURCE: Ketubot 33b:9–11.
MODELING: Rava’s analogy separates the actor from the payer. Given the monetary obligation of the thief, test the claim that this example necessarily combines both consequences on one person. -/

def separatedActors (p : Person) (thief : Nat) (actor : Nat) (person : Nat) := p=rava ∧ (person=thief ∧ person=actor)

theorem criterion (thief : Nat) (actor : Nat) (person : Nat) (h : thief≠actor) : ¬separatedActors rava thief actor person := by
  unfold separatedActors at *
  grind

theorem consequence (thief : Nat) (actor : Nat) : separatedActors rava thief actor thief ↔ actor=thief := by
  unfold separatedActors at *
  grind

end Talmud.SeparatedActors
