import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 1:1:6. The basis for Resh Lakish is supplied by Rabbi Yishmael’s parallel seven days of separation, service and initiation.
MODEL: Assume at most one credit per day in each column. Test how aggregate attendance constrains the three separate periods.
-/
namespace Talmud.SevenDayPreparations
open Catalog

def test (v w : Person) (s c i : Nat) := v=«rabbi-shimon-b-lakish» ∧ w=«rabbi-yishmael-b-elisha» ∧ s=7 ∧ c=7 ∧ i=7

theorem criterion (s c i : Nat) (h : s≤7) (k : c≤7) (q : i≤7) :
    test «rabbi-shimon-b-lakish» «rabbi-yishmael-b-elisha» s c i ↔ s+c+i=21 := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yishmael-b-elisha»] at * <;> grind

theorem boundary (s c i : Nat) (h : test «rabbi-shimon-b-lakish» «rabbi-yishmael-b-elisha» s c i) :
    ¬test «rabbi-shimon-b-lakish» «rabbi-yishmael-b-elisha» (s-1) (c+1) i ∧ s-1+(c+1)+i=21 := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yishmael-b-elisha»] at * <;> grind

end Talmud.SevenDayPreparations
