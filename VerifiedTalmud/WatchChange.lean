import VerifiedTalmud.Catalog

namespace Talmud.WatchChange
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 2:2:5.
MODELING: Reconcile Yohanan’s ordinary rule with the report of a second lottery using Hezekiah’s Sabbath explanation. Each modeled day has one morning lottery and one additional lottery exactly where the incoming watch differs. Count days, not individual assignments. -/

def lotteries (regular explanation : Person) (days changes total : Nat) :=
  regular=«rabbi-yochanan-b-napacha» ∧ explanation=«rabbi-hizkiyah» ∧
  changes≤days ∧ total=days+changes

theorem possible (d t : Nat) :
    (∃ c, lotteries «rabbi-yochanan-b-napacha» «rabbi-hizkiyah» d c t) ↔
    d≤t ∧ t≤2*d := by
  constructor
  · rintro ⟨c,h⟩
    simp [lotteries] at h
    omega
  · intro h
    exact ⟨t-d,by simp [lotteries]; omega⟩

theorem recover (d c t : Nat)
    (h : lotteries «rabbi-yochanan-b-napacha» «rabbi-hizkiyah» d c t) :
    c=t-d ∧ d-c=2*d-t := by
  simp [lotteries] at h
  omega

theorem exactWeek (t : Nat) :
    lotteries «rabbi-yochanan-b-napacha» «rabbi-hizkiyah» 7 1 t ↔ t=8 := by
  simp [lotteries]

end Talmud.WatchChange
