import VerifiedTalmud.Catalog

namespace Talmud.MealScreens
open Catalog
set_option autoImplicit false

def qualifies (p : Person) (meatEnough : Prop) (halfLogs : Nat) (excluded : Prop) :=
  p = «rabbi-yose-b-chalafta» ∧ meatEnough ∧ 2 ≤ halfLogs ∧ ¬excluded

theorem wine_gap (m : Prop) (h : Nat) (x : Prop) :
    (m ∧ 1 ≤ h ∧ ¬x) ∧ ¬qualifies «rabbi-yose-b-chalafta» m h x ↔ m ∧ h = 1 ∧ ¬x := by
  unfold qualifies
  grind

theorem context (m : Prop) (x : Prop) :
    (∃ h, qualifies «rabbi-yose-b-chalafta» m h x) ↔ m ∧ ¬x := by
  constructor
  · rintro ⟨h,_,a,_,b⟩
    exact ⟨a,b⟩
  · exact fun h => ⟨2,rfl,h.1,Nat.le_refl _,h.2⟩

end Talmud.MealScreens
