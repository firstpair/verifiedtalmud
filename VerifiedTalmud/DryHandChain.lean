import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 24b:7. Rabbi and Rabbi Yose son of Rabbi Yehuda disagree between transmissible impurity and mere disqualification of sacrificial food.
MODEL: Count food contacts after the second hand. Model a single unbroken chain terminating at degree four, excluding teruma.
-/
namespace Talmud.DryHandChain
open Catalog

def test (v : Person) (contacts : Nat) := 0<contacts ∧ contacts≤(if v=«rabi» then 2 else 1)

theorem witness (n : Nat) :
    test «rabi» n ∧ ¬test «rabbi-yose-b-yehudah» n ↔ n=2 := by
  simp [test,«rabi»,«rabbi-yose-b-yehudah»] at * <;> omega

theorem agreement (n : Nat) :
    (∀ k, k≤n → (test «rabi» k ↔ test «rabbi-yose-b-yehudah» k)) ↔ n≤1 := by
  constructor
  · intro h; have p:=h 2; simp [test,«rabi»,«rabbi-yose-b-yehudah»] at p; omega
  · intro h k a; simp [test,«rabi»,«rabbi-yose-b-yehudah»]; omega

end Talmud.DryHandChain
