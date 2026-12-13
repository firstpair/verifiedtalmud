import VerifiedTalmud.Catalog

namespace Talmud.PrayerHours
open Catalog
set_option autoImplicit false

/- Compare the two sittings with the subsequent description of
   one hour in each phase. Use a common unit, without clock conversion. -/
def routine (via : Person) (sessions waiting prayer : Nat) :=
  via = «rabbi-yehoshua-b-levi» ∧ waiting = 2*sessions ∧ prayer = sessions

theorem accounting (s w p : Nat) (h : routine «rabbi-yehoshua-b-levi» s w p) :
    w+p = 3*s ∧ w = 2*p := by
  have := h.2
  omega

theorem available (s budget work : Nat) :
    (∃ w p, routine «rabbi-yehoshua-b-levi» s w p ∧ w+p+work ≤ budget) ↔
    work ≤ budget ∧ s ≤ (budget-work)/3 := by
  constructor
  · rintro ⟨w,p,h,b⟩
    have := (accounting _ _ _ h).1
    omega
  · intro h
    exact ⟨2*s,s,⟨rfl,rfl,rfl⟩,by omega⟩

theorem recovery (total : Nat) :
    (∃ s w p, routine «rabbi-yehoshua-b-levi» s w p ∧ total = w+p) ↔ total%3 = 0 := by
  constructor
  · rintro ⟨s,w,p,h,b⟩
    have := (accounting _ _ _ h).1
    omega
  · intro h
    exact ⟨total/3,2*(total/3),total/3,⟨rfl,rfl,rfl⟩,by omega⟩

end Talmud.PrayerHours
