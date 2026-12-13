import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 4b:14-16. The discussion tests whether Rabbi Yoḥanan synchronizes only the ending or also the start of mention and petition. The final resolution distinguishes Temple eras.
MODEL: Compare the two proposed scopes on fixed start and end dates. Do not assign the stronger scope to the Temple period.
-/
namespace Talmud.RainSynchronizationScope
open Catalog

def test (v : Person) (mention request stopM stopR : Nat) (both : Prop) := v=«rabbi-yochanan-b-napacha» ∧ mention≤stopM ∧ request≤stopR ∧ stopM=stopR ∧ (both → mention=request)

theorem criterion (m r a b : Nat) :
    test «rabbi-yochanan-b-napacha» m r a b False ∧ ¬test «rabbi-yochanan-b-napacha» m r a b True ↔ a=b ∧ max m r≤a ∧ m≠r := by
  simp [test] at * <;> grind

theorem boundary (m r a b : Nat) (h : test «rabbi-yochanan-b-napacha» m r a b False) :
    test «rabbi-yochanan-b-napacha» m r a b True ↔ a-m=b-r := by
  simp [test] at * <;> grind

end Talmud.RainSynchronizationScope
