import VerifiedTalmud.Catalog

namespace Talmud.AlleyMinimumReading
open Catalog

/- SOURCE: Eruvin 12a:6.
MODELING: Rav Ashi’s gloss of the reduced requirement, testing only structural minima. -/

def enough (p : Person) (posts : Nat) (beams : Nat) := p=«rav-ashi» ∧ (0<posts ∨ 0<beams)

def pair (posts : Nat) (beams : Nat) := 0<posts ∧ 0<beams

def doublePost (p : Person) (posts : Nat) := p=Person.eliezer ∧ 2≤posts

theorem lowerBound (posts : Nat) (beams : Nat) : pair posts beams ∨ doublePost Person.eliezer posts → enough «rav-ashi» posts beams := by
  unfold enough pair doublePost at *
  grind

theorem separatingCases (posts : Nat) (beams : Nat) : enough «rav-ashi» posts beams ∧ ¬pair posts beams ∧ ¬doublePost Person.eliezer posts ↔ (posts=1 ∧ beams=0) ∨ (posts=0 ∧ 0<beams) := by
  unfold enough pair doublePost at *
  grind

end Talmud.AlleyMinimumReading
