import VerifiedTalmud.Catalog

namespace Talmud.ThirdImpurity
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 1:2:8.
MODELING: The readings allocate three occurrences once each and agree on the first two. Contrast the rival proposed third applications. -/

def counting (p : Person) (spouse : Nat) (other : Nat) (heave : Nat) (levir : Nat) := p=rabi ∧ spouse=1 ∧ other=1 ∧ spouse+other+heave+levir=3

theorem singleRemainingSlot (spouse : Nat) (other : Nat) (heave : Nat) (levir : Nat) : counting rabi spouse other heave levir → (heave=1 ↔ levir=0) := by
  unfold counting at *
  grind

theorem cannotCombine (spouse : Nat) (other : Nat) (heave : Nat) (levir : Nat) : counting rabi spouse other heave levir → ¬(0<heave ∧ 0<levir) := by
  unfold counting at *
  grind

end Talmud.ThirdImpurity
