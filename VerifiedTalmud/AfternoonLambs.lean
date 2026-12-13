import VerifiedTalmud.Catalog

namespace Talmud.AfternoonLambs
open Catalog
set_option autoImplicit false

/- Number of lambs allocated to the morning. -/
def morning (report : Person) (count : Nat) :=
  (report = «rabbi-akiva» ∧ count = 7) ∨ (report = «rabbi-yochanan-b-napacha» ∧ count = 0)

theorem distinguish (x y : Nat) (a : morning «rabbi-akiva» x) (b : morning «rabbi-yochanan-b-napacha» y) :
    x-y = 7 ∧ y < x := by
  simp [morning,show «rabbi-akiva» ≠ «rabbi-yochanan-b-napacha» by decide,show «rabbi-yochanan-b-napacha» ≠ «rabbi-akiva» by decide] at a b
  omega

theorem partial_allocation (n : Nat) (h : 0 < n) (u : n < 7) :
    ¬morning «rabbi-akiva» n ∧ ¬morning «rabbi-yochanan-b-napacha» n := by
  unfold morning
  grind

end Talmud.AfternoonLambs
