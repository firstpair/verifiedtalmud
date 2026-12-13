import VerifiedTalmud.Catalog

namespace Talmud.MealPermutation
open Catalog
set_option autoImplicit false

def revised (p : Person) (general workers scholars : Nat) :=
  p = «rav-pappa» ∧ general=4 ∧ general < workers ∧ workers < scholars ∧ scholars ≤ 6

theorem recover (g w s : Nat) :
    revised «rav-pappa» g w s ↔ g=4 ∧ w=5 ∧ s=6 := by
  unfold revised at *
  grind

theorem displacement (g w s : Nat) (h : revised «rav-pappa» g w s) :
    6-g=(w-4)+(s-5) ∧ 6-g=2 := by
  unfold revised at *
  grind

end Talmud.MealPermutation
