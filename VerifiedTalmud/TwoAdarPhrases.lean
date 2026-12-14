import VerifiedTalmud.Catalog

namespace Talmud.TwoAdarPhrases
open Catalog

/- SOURCE: Megillah 7a:1.
MODELING: Read each year as exactly one observance and second as requiring Adar II without itself excluding Adar I. -/

def yearly (first : Prop) (second : Prop) := ¬(first ↔ second)

def laterMonth (second : Prop) := second

theorem uniqueJointSolution (first : Prop) (second : Prop) : yearly first second ∧ laterMonth second ↔ ¬first ∧ second := by
  unfold yearly laterMonth at *
  grind

theorem independentTextualWork  : yearly True False ∧ ¬laterMonth False ∧ laterMonth True ∧ ¬yearly True True := by
  unfold yearly laterMonth at *
  grind

end Talmud.TwoAdarPhrases
