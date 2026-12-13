import VerifiedTalmud.Catalog

namespace Talmud.FestivalSearch
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 2:6:1–2.
MODELING: Let f be the last of the three festival dates and a the first date by which neighbors know. Work with whole days. Keep the later historical changes separate from the two named rules. -/

def stop (p : Person) (f a : Nat) :=
  if p = «rabbi-meir» then a else f + 3 + 3 + 1

theorem order (f a : Nat) :
    stop «rabbi-yehudah-b-ilai» f a < stop «rabbi-meir» f a ↔ 7 < a-f := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  simp [stop,h]
  <;> omega

theorem roundTrip (f a days : Nat) :
    f + days + days + 1 ≤ stop «rabbi-yehudah-b-ilai» f a ↔ days ≤ 3 := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  simp [stop,h]
  <;> omega

theorem unequal (f a d e : Nat) :
    (f+d+e+1 = stop «rabbi-yehudah-b-ilai» f a ∧ d ≠ 3) ↔
      d+e = 6 ∧ ((d < 3 ∧ 3 < e) ∨ (e < 3 ∧ 3 < d)) := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  simp [stop,h]
  <;> omega

end Talmud.FestivalSearch
