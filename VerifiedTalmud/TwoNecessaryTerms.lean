import VerifiedTalmud.Catalog

namespace Talmud.TwoNecessaryTerms
open Catalog

/- SOURCE: Zevachim 83b:14–15.
MODELING: Restrict to the two proposed overextensions. Each textual condition eliminates its corresponding case. This concerns the scope argument, not a general service rule. -/

def lambs (meal : Prop) (eligible : Prop) := eligible → ¬meal

def offering (living : Prop) (eligible : Prop) := eligible → ¬living

def combined (living : Prop) (meal : Prop) (eligible : Prop) := eligible → ¬meal ∧ ¬living

theorem conjunctionSufficient (living : Prop) (meal : Prop) (eligible : Prop) : lambs meal eligible ∧ offering living eligible ↔ combined living meal eligible := by
  unfold lambs offering combined at *
  grind

theorem neitherSubsumesTheOther (living : Prop) (meal : Prop) (eligible : Prop) : eligible → ¬(living ↔ meal) → (lambs meal eligible ↔ ¬offering living eligible) := by
  unfold lambs offering at *
  grind

end Talmud.TwoNecessaryTerms
