import VerifiedTalmud.Catalog

namespace Talmud.PairedComponents
open Catalog

/- SOURCE: Zevachim 110a:20–21.
MODELING: Model the two parallel cases by counting completed components. For the stated inside-then-outside sequence apply the concession when the pair is complete. No inference about an unmentioned reverse order. -/

def first (outside : Nat) := 0<outside

def eliez (p : Person) (outside : Nat) (inside : Nat) := p=Person.eliezer ∧ 0<outside ∧ outside+inside=2

theorem exactDifference (outside : Nat) (inside : Nat) : outside+inside≤2 → (first outside ∧ ¬eliez Person.eliezer outside inside ↔ outside=1 ∧ inside=0) := by
  unfold first eliez at *
  grind

theorem commonAnswer (outside : Nat) (inside : Nat) : inside=1 → outside+inside≤2 → (first outside ↔ eliez Person.eliezer outside inside) := by
  unfold first eliez at *
  grind

end Talmud.PairedComponents
