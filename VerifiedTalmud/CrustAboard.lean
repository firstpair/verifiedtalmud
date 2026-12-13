import VerifiedTalmud.Catalog

namespace Talmud.CrustAboard
open Catalog

/- SOURCE: Jerusalem Talmud Challah 2:1:4.
MODELING: On a single inward crossing, assume crust and entry are distinct times and the ship remains inside after entry. Apply Akiva's assignment to the place where the crust forms. -/

def liable (p : Person) (entry : Nat) (crust : Nat) := p=Person.akiva ∧ entry<crust

theorem outsideCase (entry : Nat) (crust : Nat) : entry≠crust → (¬liable Person.akiva entry crust ↔ crust<entry) := by
  unfold liable at *
  grind

theorem effectOfADelay (delay : Nat) (entry crust : Nat) : liable Person.akiva entry crust → (crust<entry+delay ↔ crust-entry<delay) := by
  unfold liable at *
  grind

end Talmud.CrustAboard
