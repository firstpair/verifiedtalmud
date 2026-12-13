import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 26a:7-8. Rabbi Yohanan assigns afternoon daily service to the morning winner and the second lottery report is read of incense.
MODEL: For positive numbers of days assume each privilege has a morning assignment, only incense an additional afternoon drawing. Count just those two privileges, without extending to any other exceptional schedule.
-/
namespace Talmud.DailyLotteryReuse
open Catalog

def test (v : Person) (d t i : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (0<d ∧ t=d ∧ i=d+d)

theorem criterion (d t i : Nat) (q : test «rabbi-yochanan-b-napacha» d t i) :
    t+i=3*d ∧ t<i ∧ i-t=d := by
  simp [test] at * <;> grind

theorem boundary (d t i k : Nat) (q : test «rabbi-yochanan-b-napacha» d t i) :
    test «rabbi-yochanan-b-napacha» (d+k) (t+k) (i+2*k) ∧ (test «rabbi-yochanan-b-napacha» (d+k) (t+k) (i+k) ↔ k=0) := by
  simp [test] at * <;> grind

end Talmud.DailyLotteryReuse
