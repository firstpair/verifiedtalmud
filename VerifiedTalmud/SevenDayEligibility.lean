import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 2:4:9. Rabbi Yonah transmits Reish Lakish’s geographical point. The passage separately excludes cakes that may not be eaten for the full seven days.
MODEL: Compare the two grounds for thanksgiving cakes only. Count consecutive permissible festival days starting on day one. Leave contested Nazirite cases aside.
-/
namespace Talmud.SevenDayEligibility
open Catalog

def test (v : Person) (speaker : Person) (regional : Prop) (days : Nat) (full : Prop) := v=«rabbi-yonah» ∧ speaker=«rabbi-shimon-b-lakish» ∧ regional ∧ (full → 7≤days)

theorem criterion (r : Prop) (d : Nat) :
    test «rabbi-yonah» «rabbi-shimon-b-lakish» r d False ∧ ¬test «rabbi-yonah» «rabbi-shimon-b-lakish» r d True ↔ r ∧ d<7 := by
  simp [test,«rabbi-yonah»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (r : Prop) (d k : Nat) (h : test «rabbi-yonah» «rabbi-shimon-b-lakish» r d False) :
    test «rabbi-yonah» «rabbi-shimon-b-lakish» r (d+k) True ↔ 7-d≤k := by
  simp [test,«rabbi-yonah»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.SevenDayEligibility
