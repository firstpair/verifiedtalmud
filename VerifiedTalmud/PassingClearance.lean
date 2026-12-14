import VerifiedTalmud.Catalog

namespace Talmud.PassingClearance
open Catalog

/- SOURCE: Bava Metzia 84a:3.
MODELING: Represent the space between Yishmael and Elazar by two boundaries, and the passing pair by one span in whole units. Interpret without touching strictly, without assigning real measurements. -/

def first (p : Person) (left : Nat) (edge : Nat) := p=«rabbi-yishmael-b-yose» ∧ left<edge

def second (p : Person) (right : Nat) (width : Nat) (edge : Nat) := p=«rabbi-elazar-b-shimon» ∧ edge+width<right

theorem twoMargins (left : Nat) (right : Nat) (width : Nat) (edge : Nat) : first «rabbi-yishmael-b-yose» left edge → second «rabbi-elazar-b-shimon» right width edge → left+width+2≤right := by
  unfold first second at *
  grind

theorem minimalGap (left : Nat) (right : Nat) (width : Nat) (edge : Nat) : left+width+2=right → (first «rabbi-yishmael-b-yose» left edge ∧ second «rabbi-elazar-b-shimon» right width edge ↔ edge=left+1) := by
  unfold first second at *
  grind

end Talmud.PassingClearance
