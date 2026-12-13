import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 10b:10. Shimon ben Pazi participates in competing explanations of three, five and seven. The passage leaves their assignment open.
MODEL: Explore nested panels with no withdrawals. Count initial judges and two successive increments. No assignment of analogies to speakers.
-/
namespace Talmud.IntercalationPanelGrowth
open Catalog

def test (v : Person) (start first second : Nat) := v=«rabbi-shimon-b-pazzi» ∧ start=3 ∧ start+first=5 ∧ start+first+second=7

theorem criterion (s a b : Nat) :
    test «rabbi-shimon-b-pazzi» s a b ↔ s=3 ∧ a=2 ∧ b=2 := by
  simp [test] at * <;> grind

theorem boundary (s a b : Nat) (_h : test «rabbi-shimon-b-pazzi» s a b) :
    s<a+b ∧ s>a ∧ s>b := by
  simp [test] at * <;> grind

end Talmud.IntercalationPanelGrowth
