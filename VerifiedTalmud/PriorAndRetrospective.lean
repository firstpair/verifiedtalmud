import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 3:1:6. The comparison distinguishes Abba Shaul’s initial permission from Rabbi Shimon’s retrospective simultaneous case.
MODEL: Test support in the paired simultaneous scenario only. Do not classify later sequential cases by these formulas.
-/
namespace Talmud.PriorAndRetrospective
open Catalog

def test (v : Person) (p : Prop) (a b : Nat) := a=b ∧ (v=«abba-shaul» ∨ v=«shimon-bar-yochai» ∧ p)

theorem criterion (p : Prop) (a b : Nat) :
    test «abba-shaul» p a b ∧ ¬test «shimon-bar-yochai» p a b ↔ a=b ∧ ¬p := by
  simp [test,«abba-shaul»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (p : Prop) (a b k : Nat) (h : test «shimon-bar-yochai» p a b) :
    test «shimon-bar-yochai» p (a+k) b ↔ k=0 := by
  simp [test,«abba-shaul»,«shimon-bar-yochai»] at * <;> grind

end Talmud.PriorAndRetrospective
