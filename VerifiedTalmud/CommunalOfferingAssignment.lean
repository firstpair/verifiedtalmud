import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 12b:3-4. Shmuel’s rule is illustrated by Shimon’s transfers between later communal occasions for the same altar purpose.
MODEL: Compare transfer within a common category with a fixed-date alternative. Leave the first destination unspecified because the Hebrew abbreviation and English differ.
-/
namespace Talmud.CommunalOfferingAssignment
open Catalog

def test (v : Person) (illustration : Person) (strict samePurpose : Prop) (original useDay : Nat) := v=«shmuel-(amora)» ∧ illustration=«shimon-bar-yochai» ∧ samePurpose ∧ original≤useDay ∧ (strict → original=useDay)

theorem criterion (s : Prop) (o u : Nat) :
    test «shmuel-(amora)» «shimon-bar-yochai» False s o u ∧ ¬test «shmuel-(amora)» «shimon-bar-yochai» True s o u ↔ s ∧ o<u := by
  simp [test,«shmuel-(amora)»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (s : Prop) (o u v : Nat) (_h : test «shmuel-(amora)» «shimon-bar-yochai» False s o u) (_k : test «shmuel-(amora)» «shimon-bar-yochai» False s u v) :
    test «shmuel-(amora)» «shimon-bar-yochai» False s o v ∧ (test «shmuel-(amora)» «shimon-bar-yochai» True s o v ↔ o=u ∧ u=v) := by
  simp [test,«shmuel-(amora)»,«shimon-bar-yochai»] at * <;> grind

end Talmud.CommunalOfferingAssignment
