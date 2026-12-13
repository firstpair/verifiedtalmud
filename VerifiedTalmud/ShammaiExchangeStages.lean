import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 2:3:9. Rabbi Yohanan and Reish Lakish disagree about whether the House of Shammai also disputes the initial exchange.
MODEL: Count disputed transactions among a initial and f final exchanges of the kind at issue. Treat the stages as disjoint without deciding which reading governs.
-/
namespace Talmud.ShammaiExchangeStages
open Catalog

def test (v : Person) (a f n : Nat) := (v=«rabbi-yochanan-b-napacha» ∧ n=f) ∨ (v=«rabbi-shimon-b-lakish» ∧ n=a+f)

theorem criterion (a f n : Nat) :
    test «rabbi-yochanan-b-napacha» a f n ∧ test «rabbi-shimon-b-lakish» a f n ↔ a=0 ∧ n=f := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (a f x y : Nat) (h : test «rabbi-yochanan-b-napacha» a f x) (k : test «rabbi-shimon-b-lakish» a f y) :
    y-x=a ∧ (2*x<y ↔ f<a) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.ShammaiExchangeStages
