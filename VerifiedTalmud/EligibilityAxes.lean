import VerifiedTalmud.Catalog

namespace Talmud.EligibilityAxes
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 8:4:1.
MODELING: Reconstruct Joshua’s paired reports under the competing tests of prior qualification and possible recovery. Treat them as textual criteria alone and keep them independent before applying the examples. -/

def qualifies (p : Person) past (recovery : Prop) :=
 (p=Person.akiva ∧ (past)) ∨ (p=Person.eliezer ∧ (recovery))

theorem contrast past (recovery : Prop) : qualifies Person.akiva past recovery ∧ ¬qualifies Person.eliezer past recovery ↔ past ∧ ¬recovery := by
  have ne : Person.akiva ≠ Person.eliezer := by decide
  unfold qualifies; grind

theorem intersection past (recovery : Prop) : qualifies Person.eliezer past recovery ∧ ¬qualifies Person.akiva past recovery ↔ recovery ∧ ¬past := by
  have ne : Person.akiva ≠ Person.eliezer := by decide
  unfold qualifies; grind

end Talmud.EligibilityAxes
