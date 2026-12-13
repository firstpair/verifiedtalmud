import VerifiedTalmud.Catalog

namespace Talmud.DailyBlessings
open Catalog
set_option autoImplicit false

/-! SOURCE Rabbi Meir's daily hundred. MODEL available counts
of independently valid blessings rather than numbers of foods. -/
def meets (p : Person) (base spices fruit : Nat) :=
  p = «rabbi-meir» ∧ 100 ≤ base + spices + fruit

theorem least_extra (b s f : Nat) :
    meets «rabbi-meir» b s f ↔ 100-(b+s) ≤ f := by
  simp [meets]
  omega

theorem feasible (b s f : Nat) :
    (∃ x y, x ≤ s ∧ y ≤ f ∧ meets «rabbi-meir» b x y) ↔ 100-b ≤ s+f := by
  constructor
  · rintro ⟨x,y,a,c,k⟩
    unfold meets at k
    omega
  · intro h
    exact ⟨s,f,by simp [meets]; omega⟩

theorem two_days (a b stock : Nat) :
    (∃ x y, x+y ≤ stock ∧ meets «rabbi-meir» a x 0 ∧ meets «rabbi-meir» b y 0)
      ↔ (100-a)+(100-b) ≤ stock := by
  constructor
  · rintro ⟨x,y,h,k,l⟩
    unfold meets at k l
    omega
  · intro h
    exact ⟨100-a,100-b,h,by simp [meets]; omega⟩

theorem no_carry (surplus : Nat) :
    ∃ a b, 200 + surplus ≤ a+b ∧ meets «rabbi-meir» a 0 0 ∧ ¬meets «rabbi-meir» b 0 0 :=
  ⟨200+surplus,0,by simp [meets]; omega⟩

end Talmud.DailyBlessings
