import VerifiedTalmud.Catalog

namespace Talmud.MonthlyReview
open Catalog

/- SOURCE: Berakhot 38b:10.
MODELING: Take Zeira’s description of Hiyya’s review with Yohanan as an uninterrupted thirty-day schedule. Start immediately after one review. -/

def reviews (student teacher : Person) (days : Nat) := if student=«rabbi-chiyya-b-abba» ∧ teacher=«rabbi-yochanan-b-napacha» then days/30 else 0

theorem step (n : Nat) : reviews «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» (n+30)=reviews «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» n+1 := by
  simp [reviews] <;> omega

theorem interval (n k : Nat) : reviews «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» n=k ↔ 30*k≤n ∧ n<30*(k+1) := by
  simp [reviews]; omega

end Talmud.MonthlyReview
