import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 3:9:8. The discussion contrasts two liabilities with a possible reading of the repeated oath as reinforcement.
MODEL: Keep Reish Lakish’s count conditional given the question and final agreement language. Count the initial liability plus another only where the repetition binds independently.
-/
namespace Talmud.SameDayLoafOaths
open Catalog

def test (v : Person) (i : Prop) (n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ n=2 ∨ v=«rabbi-shimon-b-lakish» ∧ (i ∧ n=2 ∨ ¬i ∧ n=1)

theorem criterion (i : Prop) (n : Nat) (q : test «rabbi-yochanan-b-napacha» i n) :
    test «rabbi-shimon-b-lakish» i n ↔ i := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (i : Prop) (n m : Nat) (q : test «rabbi-yochanan-b-napacha» i n) (h : test «rabbi-shimon-b-lakish» i m) :
    m≤n ∧ (m+1=n ↔ ¬i) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.SameDayLoafOaths
