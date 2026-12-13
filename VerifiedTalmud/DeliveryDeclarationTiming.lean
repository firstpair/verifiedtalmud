import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 9:1:6. Shimon ben Elazar requires declaration at delivery as quoted by Yoḥanan.
MODEL: Test that necessary timing condition against a weaker rule allowing declaration while still held. No other conditions addressed.
-/
namespace Talmud.DeliveryDeclarationTiming
open Catalog

def test (v : Person) (strict : Prop) (delivery declaration lastHeld : Nat) := v=«rabbi-shimon-b-elazar» ∧ delivery≤declaration ∧ declaration≤lastHeld ∧ (strict → declaration=delivery)

theorem criterion (d s l : Nat) :
    test «rabbi-shimon-b-elazar» False d s l ∧ ¬test «rabbi-shimon-b-elazar» True d s l ↔ d<s ∧ s≤l := by
  simp [test] at * <;> grind

theorem boundary (d s l : Nat) (_h : test «rabbi-shimon-b-elazar» True d s l) :
    test «rabbi-shimon-b-elazar» True d (s+1) (l+1) ↔ False := by
  simp [test] at * <;> grind

end Talmud.DeliveryDeclarationTiming
