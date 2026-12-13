import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 20a:7. Rav’s counting case prompts a distinction between contradictory totals and separate enumerated positions.
MODEL: Model one through two and three through five as adjacent ranges, not rival assertions of a complete count.
-/
namespace Talmud.TwoAndFiveCounting
open Catalog

def test (v : Person) (i k : Nat) := v=«rav» ∧ ((1≤i ∧ i≤k) ∨ (k<i ∧ i≤5))

theorem criterion (i k : Nat) (h : k≤5) :
    test «rav» i k ↔ 1≤i ∧ i≤5 := by
  simp [test] at * <;> grind

theorem boundary (i k : Nat) (h : test «rav» i 2) (q : i≤k) (r : 2<i) :
    3≤k ∧ 3≤i ∧ i≤5 := by
  simp [test] at * <;> grind

end Talmud.TwoAndFiveCounting
