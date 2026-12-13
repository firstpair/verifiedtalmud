import VerifiedTalmud.Catalog

namespace Talmud.DoubleSubstitution
open Catalog

/- SOURCE: Zevachim 30b:3–5.
MODELING: Yohanan reports agreement on explicit sequencing and explicit dependence. Compare Meir and Yose on whether both designations take effect under the repeated formula, treating explicit sequencing as the default remaining case. -/

def doubleSubstitution (p : Person) (linked : Prop) (repeated : Prop) :=
 (p=«rabbi-meir» ∧ (linked)) ∨ (p=«rabbi-yose-b-chalafta» ∧ (linked ∨ repeated))

theorem contrast (linked : Prop) (repeated : Prop) : doubleSubstitution «rabbi-yose-b-chalafta» linked repeated ∧ ¬doubleSubstitution «rabbi-meir» linked repeated ↔ repeated ∧ ¬linked := by
  have ne : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold doubleSubstitution; grind

theorem intersection (linked : Prop) (repeated : Prop) : (doubleSubstitution «rabbi-meir» linked repeated ↔ doubleSubstitution «rabbi-yose-b-chalafta» linked repeated) ↔ ¬repeated ∨ linked := by
  have ne : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold doubleSubstitution; grind

end Talmud.DoubleSubstitution
