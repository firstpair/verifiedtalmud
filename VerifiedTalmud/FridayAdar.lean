import VerifiedTalmud.Catalog

namespace Talmud.FridayAdar
open Catalog
set_option autoImplicit false

def reading (p : Person) (friday sabbath : Nat) :=
  (p = «rav-zera» ∧ sabbath + 6 = friday) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ sabbath = friday + 1)

theorem distance (f a b : Nat) (x : reading «rav-zera» f a) (y : reading «rabbi-yochanan-b-napacha» f b) :
    b = a + 7 := by
  simp [reading,show «rav-zera» ≠ «rabbi-yochanan-b-napacha» by decide,show «rabbi-yochanan-b-napacha» ≠ «rav-zera» by decide] at x y
  omega

theorem purim (f s : Nat) (h : reading «rabbi-yochanan-b-napacha» f s) :
    s+7 < f+13 ∧ f+13 < s+14 := by
  simp [reading,show «rabbi-yochanan-b-napacha» ≠ «rav-zera» by decide] at h
  omega

end Talmud.FridayAdar
