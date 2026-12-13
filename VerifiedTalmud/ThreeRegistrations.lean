import VerifiedTalmud.Catalog

namespace Talmud.ThreeRegistrations
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 8:1:9.
MODELING: Represent the successive registrations following the two releases in the stated example. Require the order to be strict without deciding whether eating from all is allowed. -/

def chronology (first : Nat) (second : Nat) (third : Nat) := first<second ∧ second<third

theorem minimumSeparation (first : Nat) (second : Nat) (third : Nat) : chronology first second third → first+2≤third := by
  unfold chronology at *
  grind

theorem uniqueMiddle (first : Nat) (second : Nat) (third : Nat) : first+2=third → (chronology first second third ↔ second=first+1) := by
  unfold chronology at *
  grind

end Talmud.ThreeRegistrations
