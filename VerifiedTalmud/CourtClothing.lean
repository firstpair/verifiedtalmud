import VerifiedTalmud.Catalog

namespace Talmud.CourtClothing
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 3:9:7.
MODELING: Ishmael’s two stated routes to equality. Dress is represented by comparable ranks, without assigning prices. -/

def adjusted (p : Person) (first : Nat) (second : Nat) (newFirst : Nat) (newSecond : Nat) := p=«rabbi-yishmael-b-elisha» ∧ ((newFirst=second ∧ newSecond=second) ∨ (newSecond=first ∧ newFirst=first))

theorem noIntermediateRank (first : Nat) (second : Nat) (newFirst : Nat) (newSecond : Nat) : adjusted «rabbi-yishmael-b-elisha» first second newFirst newSecond → newFirst=newSecond ∧ (newFirst=first ∨ newFirst=second) := by
  unfold adjusted at *
  grind

theorem exactlyOneChange (first : Nat) (second : Nat) (newFirst : Nat) (newSecond : Nat) : adjusted «rabbi-yishmael-b-elisha» first second newFirst newSecond → first≠second → (first=newFirst ↔ second≠newSecond) := by
  unfold adjusted at *
  grind

end Talmud.CourtClothing
