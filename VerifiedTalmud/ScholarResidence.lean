import VerifiedTalmud.Catalog

namespace Talmud.ScholarResidence
open Catalog

/- SOURCE: Sanhedrin 17b:10.
MODELING: Take the charity staffing figures as minima, grouping the other services as an independent requirement. Akiva adds varieties of fruit. -/

def base (collectors : Nat) (distributors : Nat) (other : Prop) := collectors≥2 ∧ distributors≥3 ∧ other

def strict (p : Person) (collectors : Nat) (distributors : Nat) (other : Prop) (fruit : Prop) := p=Person.akiva ∧ collectors≥2 ∧ distributors≥3 ∧ other ∧ fruit

theorem addedCriterion (collectors : Nat) (distributors : Nat) (other : Prop) (fruit : Prop) : base collectors distributors other ∧ ¬strict Person.akiva collectors distributors other fruit ↔ base collectors distributors other ∧ ¬fruit := by
  unfold base strict at *
  grind

theorem roleBottleneck (collectors : Nat) (distributors : Nat) (other : Prop) (fruit : Prop) : strict Person.akiva collectors distributors other fruit → collectors+distributors=5 → collectors=2 ∧ distributors=3 := by
  unfold strict at *
  grind

end Talmud.ScholarResidence
