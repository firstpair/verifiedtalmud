import VerifiedTalmud.Catalog

namespace Talmud.VerseAssignments
open Catalog

/- SOURCE: Zevachim 107a:7–11.
MODELING: Track cited textual hooks for two conclusions, separation of cases and completeness. Number the successive hooks Or, bring it, do it from zero. Retain both completeness hooks attributed to Ishmael. -/

def usesHook (p : Person) (whole : Prop) (n : Nat) :=
 (p=«rabbi-yishmael-b-elisha» ∧ ((¬whole ∧ n=0) ∨ (whole ∧ (n=1 ∨ n=2)))) ∨
 (p=Person.akiva ∧ ((¬whole ∧ n=1) ∨ (whole ∧ n=2)))

theorem same (w : Prop) (n : Nat) : usesHook Person.akiva w n ∧ usesHook «rabbi-yishmael-b-elisha» w n ↔ w ∧ n=2 := by
  have ne : Person.akiva ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold usesHook; grind

theorem shift (n : Nat) (h : usesHook Person.akiva False n) : usesHook «rabbi-yishmael-b-elisha» True n := by
  have ne : Person.akiva ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold usesHook at *; grind

end Talmud.VerseAssignments
