import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 4:5:3. Yehudah ben Abba testifies to the morning offering at four hours after the unexpected substitution of kids and discovery of lambs.
MODEL: Test compatibility of an inclusive hour limit with this one report. Delay is measured from an earlier planned hour, without inferring an actual schedule.
-/
namespace Talmud.FourthHourLamb
open Catalog

def test (v : Person) (planned delay limit : Nat) := v=«rebbi-yehudah-b-abba» ∧ planned+delay=4 ∧ planned+delay≤limit

theorem criterion (p l : Nat) :
    (∃ d, test «rebbi-yehudah-b-abba» p d l) ↔ p≤4 ∧ 4≤l := by
  constructor
  · rintro ⟨d,_,h,k⟩
    omega
  · intro h
    exact ⟨4-p,rfl,by omega⟩

theorem boundary (p q d e l : Nat) (h : test «rebbi-yehudah-b-abba» p d l) (k : test «rebbi-yehudah-b-abba» q e l) :
    p<q ↔ e<d := by
  simp [test] at * <;> grind

end Talmud.FourthHourLamb
