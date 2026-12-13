import VerifiedTalmud.Catalog

namespace Talmud.CountedOccurrences
open Catalog

/- SOURCE: Sanhedrin 81b:5–8.
MODELING: Only the logic of presumption. Under the proposed common threshold of three, compare counts including the current event with prior completed dispositions in Abba Shaul’s branch. Assume one disposition per earlier event. -/

def established (p : Person) (previous : Nat) :=
 (p=«rabban-shimon-b-gamliel-(ii)» ∧ 3≤previous+1) ∨ (p=«abba-shaul» ∧ 3≤previous)

theorem gap (n : Nat) : established «rabban-shimon-b-gamliel-(ii)» n ∧ ¬established «abba-shaul» n ↔ n=2 := by
  have ne : «rabban-shimon-b-gamliel-(ii)» ≠ «abba-shaul» := by decide
  unfold established; grind

theorem shift (n : Nat) : established «rabban-shimon-b-gamliel-(ii)» n ↔ established «abba-shaul» (n+1) := by
  have ne : «rabban-shimon-b-gamliel-(ii)» ≠ «abba-shaul» := by decide
  unfold established; grind

end Talmud.CountedOccurrences
