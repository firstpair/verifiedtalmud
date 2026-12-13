import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 51b:3-4. Rava’s proposed equal one-step elevation meets the objection that Rabbi Shimon gives both cases one outcome.
MODEL: Use abstract ordinal ranks increasing with severity, with no procedural content. Compare the proposed increments to the equality condition alone.
-/
namespace Talmud.EqualRankIncrement
open Catalog

def test (v : Person) (a b c d : Nat) := (v=«rava» ∧ c=a+1 ∧ d=b+1) ∨ (v=«shimon-bar-yochai» ∧ c=d)

theorem criterion (a b c d : Nat) (h : test «rava» a b c d) :
    test «shimon-bar-yochai» a b c d ↔ a=b := by
  simp [test,«rava»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (a b c d : Nat) (q : a<b) (h : test «rava» a b c d) :
    c<d ∧ d-c=b-a ∧ ¬test «shimon-bar-yochai» a b c d := by
  simp [test,«rava»,«shimon-bar-yochai»] at * <;> grind

end Talmud.EqualRankIncrement
