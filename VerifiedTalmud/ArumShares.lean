import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 5:2:8. The Hebrew gives a quarter for three years, a third for two and a half for one. The English gives half for two and omits the third entry. Yose and Hizkiyah apply the schedule to different planting dates.
MODEL: Normalize a divisible crop to twelve portions. Treat the timing readings as alternatives rather than cumulative claims.
-/
namespace Talmud.ArumShares
open Catalog

def tableShare (years unit : Nat) := 12 * unit / (years+1)

def applies (v : Person) (eve : Prop) :=
  if v = «rabbi-yose-b-zevida» then ¬ eve else eve

theorem timing (e : Prop) :
    applies «rabbi-yose-b-zevida» e ↔ ¬ applies «rabbi-hizkiyah» e := by
  simp [applies, «rabbi-yose-b-zevida», «rabbi-hizkiyah»]

theorem schedule (n : Nat) :
    tableShare 1 n = 6*n ∧ tableShare 2 n = 4*n ∧ tableShare 3 n = 3*n := by
  unfold tableShare
  omega

theorem discrepancy (n : Nat) :
    12*n/2 - tableShare 2 n = 2*n := by
  unfold tableShare
  omega

open scoped Classical in
theorem combined (u : Nat) (e : Prop) :
    (if applies «rabbi-yose-b-zevida» e then tableShare 2 u else 0) +
    (if applies «rabbi-hizkiyah» e then tableShare 2 u else 0) = 4*u := by
  by_cases h : e <;> simp [applies, «rabbi-yose-b-zevida», «rabbi-hizkiyah»,h, (schedule u).2.1]

end Talmud.ArumShares
