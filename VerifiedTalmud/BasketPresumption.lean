import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 82a:11-14. Reish Lakish requires a surplus of ordinary produce. Rabbi Yoḥanan does not require it under the stated attribution.
MODEL: Assume the two baskets and unknown assignment, with positive quantities in common units. Restrict to the quantity condition.
-/
namespace Talmud.BasketPresumption
open Catalog

def test (v : Person) (ordinary sacred : Nat) := 0<ordinary ∧ 0<sacred ∧ (v=«rabbi-yochanan-b-napacha» ∨ sacred<ordinary)

theorem contrast (o s : Nat) :
    test «rabbi-yochanan-b-napacha» o s ∧ ¬test «rabbi-shimon-b-lakish» o s ↔ 0<o ∧ o≤s := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> omega

theorem minimum (o s k : Nat) (h : test «rabbi-yochanan-b-napacha» o s) :
    test «rabbi-shimon-b-lakish» (o+k) s ↔ s+1-o≤k := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> omega

end Talmud.BasketPresumption
