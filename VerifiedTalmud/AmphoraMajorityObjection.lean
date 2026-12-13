import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 8:4:3. The objection tests the proposed division of the first amphora case by counting Rabbi Meir and Rabbi Shimon against Rabbi Yose.
MODEL: Hypothetical votes for burning only under the challenged interpretation, not final rulings.
-/
namespace Talmud.AmphoraMajorityObjection
open Catalog

def test (v : Person) (n : Nat) := (v=«rabbi-meir» ∨ v=«shimon-bar-yochai») ∧ n=1 ∨ v=«rabbi-yose-b-chalafta» ∧ n=0

theorem criterion (a b c : Nat) (h : test «rabbi-meir» a) (i : test «shimon-bar-yochai» b) (j : test «rabbi-yose-b-chalafta» c) :
    2*(a+b+c)>3 ∧ 2*(a+c)≤2 ∧ 2*(b+c)≤2 := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (a b c x : Nat) (h : test «rabbi-meir» a) (i : test «shimon-bar-yochai» b) (j : test «rabbi-yose-b-chalafta» c) :
    2*(a+b+c)>3+x ↔ x=0 := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.AmphoraMajorityObjection
