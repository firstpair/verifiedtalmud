import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 25b:1-4. The discussion attributes distinct treatment of self and external choices to Rabbi Yehuda and poses the parallel for Rabbi Shimon.
MODEL: Encode only the proposed readings of the cited examples as a two-valued profile. The argument does not settle retroactive clarification generally.
-/
namespace Talmud.ClarificationByAgent
open Catalog

def test (v : Person) (s e : Prop) := (v=«rabbi-yehudah-b-ilai» ∨ v=«shimon-bar-yochai») ∧ ¬s ∧ e

theorem criterion (s e : Prop) (h : test «rabbi-yehudah-b-ilai» s e) :
    test «shimon-bar-yochai» s e ∧ ¬test «shimon-bar-yochai» e s := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (s e x y : Prop) (h : test «rabbi-yehudah-b-ilai» s e) (k : test «shimon-bar-yochai» x y) :
    (s ↔ x) ∧ (e ↔ y) ∧ ¬(s ↔ y) := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.ClarificationByAgent
