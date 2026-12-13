import VerifiedTalmud.Catalog

namespace Talmud.FieldRecall
open Catalog
set_option autoImplicit false

/- In the two cases reported in Rav's name, writing is still
   retractable. Count the fields that can also be retracted. -/
def fields (p : Person) (plain conditional : Nat) :=
  if p = «rav» then conditional else plain+conditional

theorem recover (a b deeds land : Nat) :
    a+b=deeds ∧ fields «rav» a b=land ↔
      land ≤ deeds ∧ a=deeds-land ∧ b=land := by
  simp [fields]
  omega

theorem indistinguishable (n : Nat) (h : n>0) :
    ∃ a b c d, a+b=n ∧ c+d=n ∧ fields «rav» a b ≠ fields «rav» c d := by
  exact ⟨0,n,n,0,by simp [fields]; omega⟩

end Talmud.FieldRecall
