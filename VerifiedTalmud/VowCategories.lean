import VerifiedTalmud.Catalog

namespace Talmud.VowCategories
open Catalog
set_option autoImplicit false

def grouping (p : Person) (a b : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ a+b = 9 ∧ a > 0 ∧ b > 0

theorem large_class (a b : Nat) (h : grouping «rabbi-yochanan-b-napacha» a b) :
    (5 ≤ a ∨ 5 ≤ b) ∧ ¬(5 ≤ a ∧ 5 ≤ b) := by
  unfold grouping at h
  omega

theorem nearest (a b : Nat) (h : grouping «rabbi-yochanan-b-napacha» a b) (o : a ≤ b) :
    b-a = 1 ↔ a = 4 ∧ b = 5 := by
  unfold grouping at h
  omega

end Talmud.VowCategories
