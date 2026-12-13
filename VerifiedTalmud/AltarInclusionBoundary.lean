import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 40b:2-5. Rabbi Shimon includes the listed service disqualifications in the rule against removal but excludes another list.
MODEL: Apply only after ascent and within the enumerated classes. Treat the second list as exceptions to the proposed generalization.
-/
namespace Talmud.AltarInclusionBoundary
open Catalog

def test (v : Person) (ascended ordinary included excluded : Prop) := v=«shimon-bar-yochai» ∧ ascended ∧ (ordinary ∨ included) ∧ ¬excluded

theorem criterion (a o i x : Prop) :
    (test «shimon-bar-yochai» a o i x ∧ ¬test «shimon-bar-yochai» a o False x) ↔ a ∧ i ∧ ¬o ∧ ¬x := by
  simp [test] at * <;> grind

theorem boundary (a o i x : Prop) :
    (test «shimon-bar-yochai» a o i False ∧ ¬test «shimon-bar-yochai» a o i x) ↔ a ∧ x ∧ (o ∨ i) := by
  simp [test] at * <;> grind

end Talmud.AltarInclusionBoundary
