import VerifiedTalmud.Catalog

namespace Talmud.DishGrounds
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 9:11:1.
MODELING: Within the three listed grounds assume nested expansions from the stricter school through the other school to Akiva. No claim about other grounds or current practice. -/

def ground (p : Person) (indecent dish preference : Prop) :=
 indecent ∨ dish ∨ (p=Person.akiva ∧ preference)

theorem extra (i d f : Prop) : ground Person.akiva i d f ∧ ¬(i ∨ d) ↔ f ∧ ¬i ∧ ¬d := by
  unfold ground at *
  grind

theorem split (i d f : Prop) (h : ¬i) (k : ground Person.akiva i d f) : (d ∧ ¬f) ∨ (f ∧ ¬d) ∨ (f ∧ d) := by
  unfold ground at *
  grind

end Talmud.DishGrounds
