import VerifiedTalmud.Megillah
import VerifiedTalmud.Catalog

namespace Talmud.EarlierDates
open Catalog
set_option autoImplicit false

open Megillah

/- Remove the ordinary dates and the independently accounted-for
   thirteenth from the reading table. -/
def additional (speaker : Person) (date : Nat) :=
  speaker = «rabbi-shmuel-b-yitzhak» ∧ (∃ d p, reading d p = date) ∧
    date ≠ 13 ∧ date ≠ 14 ∧ date ≠ 15

theorem two_dates (n : Nat) :
    additional «rabbi-shmuel-b-yitzhak» n ↔ n=11 ∨ n=12 := by
  simp [additional,exact_range]
  omega

theorem pair (a b : Nat) (h : a < b)
    (x : additional «rabbi-shmuel-b-yitzhak» a)
    (y : additional «rabbi-shmuel-b-yitzhak» b) : a=11 ∧ b=12 := by
  rw [two_dates] at x y
  omega

theorem which_town (d : Day) :
    additional «rabbi-shmuel-b-yitzhak» (reading d .town) ↔ d = .sabbath := by
  rw [two_dates]
  cases d <;> decide

end Talmud.EarlierDates
