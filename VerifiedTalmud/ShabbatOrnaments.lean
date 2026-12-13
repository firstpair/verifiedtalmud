import VerifiedTalmud.Catalog

namespace Talmud.ShabbatOrnaments
open Catalog
set_option autoImplicit false

def ceiling (p : Person) (regular : Nat) :=
  regular ≤ if p = «rabbi-yochanan-b-napacha» then 5 else 7

theorem separation (n : Nat) :
    ceiling «rabbi-chanina-b-chama» n ∧ ¬ceiling «rabbi-yochanan-b-napacha» n ↔ n = 6 ∨ n = 7 := by
  simp [ceiling,show «rabbi-chanina-b-chama» ≠ «rabbi-yochanan-b-napacha» by decide]
  omega

def counted (p : Person) (total curved ordinary : Nat) :=
  p = «rabbi-yose-b-chanina» ∧ total = curved + ordinary

theorem adjusted (t c n : Nat) (h : counted «rabbi-yose-b-chanina» t c n) :
    ceiling «rabbi-chanina-b-chama» n ∧ ¬ceiling «rabbi-yochanan-b-napacha» n ↔ c+6 ≤ t ∧ t ≤ c+7 := by
  rw [separation]
  unfold counted at h
  omega

end Talmud.ShabbatOrnaments
