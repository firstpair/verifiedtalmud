import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 3:4:1. The hundred-day vow is interrupted on day 100 or 101. Eliezer and the anonymous position attach different losses to the two dates.
MODEL: counts describe days invalidated, not total elapsed calendar time. No interpolation beyond the two cases.
-/
namespace Talmud.HundredthDay
open Catalog

def reset (v : Option Person) (day lost : Nat) :=
  (v=none ∧ ((day=100 ∧ lost=100) ∨ (day=101 ∧ lost=30))) ∨
  (v=some «rabbi-eliezer-b-hyrcanus» ∧ ((day=100 ∧ lost=30) ∨ (day=101 ∧ lost=7)))

theorem margins (n a b : Nat) (x : reset none n a)
    (y : reset (some «rabbi-eliezer-b-hyrcanus») n b) :
    b<a ∧ (a-b=70 ↔ n=100) ∧ (a-b=23 ↔ n=101) := by
  simp [reset] at *
  omega

theorem ambiguous (k : Nat) :
    (∃ i j, reset none i k ∧ reset (some «rabbi-eliezer-b-hyrcanus») j k) ↔ k=30 := by
  constructor
  · rintro ⟨i,j,h,t⟩
    simp [reset] at *
    omega
  · rintro rfl
    exact ⟨101,100,by simp [reset]⟩

theorem crossed (i j n : Nat) (a : reset none i n)
    (b : reset (some «rabbi-eliezer-b-hyrcanus») j n) :
    i = j+1 := by
  simp [reset] at *
  omega

end Talmud.HundredthDay
