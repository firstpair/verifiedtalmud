import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 5:2:6. Rabbi Yoḥanan disqualifies the case of proper initial purpose and wrong projected sprinkling. Reish Lakish would accept it.
MODEL: Compare the two outcomes with other defects held common. Do not resolve whether the latter denies transfer itself or its invalidating effect.
-/
namespace Talmud.ProjectedSprinkling
open Catalog

def test (v : Person) (other projected : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (projected ∨ other) ∨ v=«rabbi-shimon-b-lakish» ∧ other

theorem criterion (o p : Prop) :
    test «rabbi-yochanan-b-napacha» o p ∧ ¬test «rabbi-shimon-b-lakish» o p ↔ p ∧ ¬o := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (o : Prop) :
    (∀ p : Prop, test «rabbi-yochanan-b-napacha» o p ↔ test «rabbi-shimon-b-lakish» o p) ↔ o := by
  constructor
  · intro h
    have q := h True
    simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at q
    grind
  · intro h p
    simp [test,h,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]

end Talmud.ProjectedSprinkling
