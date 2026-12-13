import VerifiedTalmud.Catalog

namespace Talmud.StudyTotals
open Catalog

/- SOURCE: Taanit 8a:3.
MODELING: Compare the reported fortyfold and twenty-fourfold reviews on repeated study units before the two teachers. Use the teachers to identify the two settings without deciding which Rav Adda bar Ahava is meant. -/

def reviews (teacher : Person) (n : Nat) := if teacher=«rabbi-yochanan-b-napacha» then 40*n else 24*n

theorem ratio (m n : Nat) : reviews «rabbi-yochanan-b-napacha» m = reviews rava n ↔ 5*m=3*n := by
  have h : rava ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [reviews,h] <;> omega

theorem least (m n : Nat) (hm : 0<m) (e : reviews «rabbi-yochanan-b-napacha» m = reviews rava n) : reviews «rabbi-yochanan-b-napacha» 3 = reviews rava 5 ∧ 120≤reviews «rabbi-yochanan-b-napacha» m := by
  have h : rava ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [reviews,h] at * <;> omega

end Talmud.StudyTotals
