import VerifiedTalmud.Catalog

namespace Talmud.TwoNearestTowns
open Catalog

/- SOURCE: Bekhorot 18a:2–4.
MODELING: Assume exact measurement as in the reply. Restrict to two towns and ask only whether the first counts as nearest under strict singularity or Eliezer's inclusive comparison. -/

def unique (left : Nat) (right : Nat) := left<right

def inclusive (p : Person) (left : Nat) (right : Nat) := p=Person.eliezer ∧ left≤right

theorem exactLocusOfDispute (left : Nat) (right : Nat) : inclusive Person.eliezer left right ∧ ¬unique left right ↔ left=right := by
  unfold unique inclusive at *
  grind

theorem whenNeitherIsUnique (left : Nat) (right : Nat) : ¬unique left right ∧ ¬unique right left ↔ inclusive Person.eliezer left right ∧ inclusive Person.eliezer right left := by
  unfold unique inclusive at *
  grind

end Talmud.TwoNearestTowns
