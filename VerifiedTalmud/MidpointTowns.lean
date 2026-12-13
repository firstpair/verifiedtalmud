import VerifiedTalmud.Catalog

namespace Talmud.MidpointTowns
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 9:2:1.
MODELING: Test Eliezer’s two-town rule in a one-dimensional model of two eligible towns at opposite ends of an integer segment, with no other competing towns. Do not extrapolate to unrestricted geography. -/

def joint (p : Person) (span x : Nat) :=
 p=Person.eliezer ∧ x≤span ∧ x=span-x

theorem unique (d x y : Nat) (h : joint Person.eliezer d x) (k : joint Person.eliezer d y) : x=y := by
  unfold joint at *
  grind

theorem parity (d : Nat) : (∃ x, joint Person.eliezer d x) ↔ d%2=0 := by
  simp [joint]
  constructor
  · rintro ⟨x,h,g⟩; omega
  · intro h; exact ⟨d/2,by omega,by omega⟩

end Talmud.MidpointTowns
