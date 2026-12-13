import VerifiedTalmud.Catalog

namespace Talmud.AttachedCrop
open Catalog
set_option autoImplicit false

/- Assume paired appraisals are nonnegative and the crop does
   not lower the appraised value of the property. -/
def capital (p : Person) (bare standing amount : Nat) :=
  p = «rabbi-meir» ∧ bare ≤ standing ∧ amount = standing-bare

theorem combined (a b c d x y : Nat)
    (first : capital «rabbi-meir» a b x) (second : capital «rabbi-meir» c d y) :
    capital «rabbi-meir» (a+c) (b+d) (x+y) := by
  have h := first.2
  have k := second.2
  exact ⟨rfl,by omega⟩

theorem independent_shift (a b x i j : Nat) (first : capital «rabbi-meir» a b x) :
    capital «rabbi-meir» (a+i) (b+j) x ↔ i = j := by
  have h := first.2
  simp [capital]
  omega

theorem valuation_bounds (b x : Nat) :
    (∃ a, capital «rabbi-meir» a b x) ↔ x ≤ b := by
  constructor
  · rintro ⟨a,_,ha⟩
    omega
  · intro h
    exact ⟨b-x,rfl,by omega⟩

end Talmud.AttachedCrop
