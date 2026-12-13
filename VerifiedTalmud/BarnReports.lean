import VerifiedTalmud.Catalog

namespace Talmud.BarnReports
open Catalog
set_option autoImplicit false

def decree (p : Person) (c g : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (c=1 ∧ g≤1 ∧ c≤g)

theorem nested (c g : Nat) (x : decree «rabbi-yehudah-b-ilai» c g) : c=g ∧ ¬ decree «rabbi-yehudah-b-ilai» c (g+1) := by
  unfold decree at *
  grind

theorem joint (c : Nat) (h : c=1) : decree «rabbi-yehudah-b-ilai» c c ∧ ¬ decree «rabbi-yehudah-b-ilai» c 0 := by
  unfold decree at *
  grind

end Talmud.BarnReports
