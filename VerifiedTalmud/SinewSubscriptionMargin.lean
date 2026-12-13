import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 7:11:2. Rabbi Yoḥanan counts soft sinews toward registration while Reish Lakish does not.
MODEL: Assume an independently fixed portion requirement and add recognized edible quantities on one scale. Do not infer rules about hides.
-/
namespace Talmud.SinewSubscriptionMargin
open Catalog

def test (v : Person) (m s q : Nat) := v=«rabbi-yochanan-b-napacha» ∧ q≤m+s ∨ v=«rabbi-shimon-b-lakish» ∧ q≤m

theorem criterion (m s q : Nat) :
    test «rabbi-yochanan-b-napacha» m s q ∧ ¬test «rabbi-shimon-b-lakish» m s q ↔ 0<q-m ∧ q-m≤s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (m s q k : Nat) (_h : test «rabbi-yochanan-b-napacha» m s q) (_r : ¬test «rabbi-shimon-b-lakish» m s q) :
    test «rabbi-shimon-b-lakish» (m+k) s q ↔ q-m≤k := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.SinewSubscriptionMargin
