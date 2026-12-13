import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 16b:15. Rabbah bar bar Hana answers the two couriers by appeal to their credibility about the divorce itself.
MODEL: Test the a fortiori objection only for two otherwise qualified couriers. Assume that accepting their direct testimony suffices to dispense with the extra declaration. Model the declaration as an alternative way to meet this evidentiary concern.
-/
namespace Talmud.DoubleAgentCredibility
open Catalog

def test (v : Person) (c d : Prop) := v=«rabbah-bar-bar-chanah» ∧ (c ∨ d)

theorem criterion (c d : Prop) :
    (test «rabbah-bar-bar-chanah» c d ∧ ¬test «rabbah-bar-bar-chanah» c False) ↔ d ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (c d : Prop) (q : test «rabbah-bar-bar-chanah» c d) :
    (test «rabbah-bar-bar-chanah» c (¬d) ↔ c) ∧ (¬c → d) := by
  simp [test] at * <;> grind

end Talmud.DoubleAgentCredibility
