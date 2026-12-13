import VerifiedTalmud.Catalog

namespace Talmud.RescueTeacher
open Catalog
set_option autoImplicit false

def fasts (p : Person) (a b c : Nat) := p=«rav-zera» ∧ (a=100 ∧ b=a+100 ∧ c=b+100)

theorem total (a b c : Nat) (x : fasts «rav-zera» a b c) : c=300 ∧ c=3*a ∧ c-b=b-a := by
  unfold fasts at *
  grind

theorem middle (a b c : Nat) (x : fasts «rav-zera» a b c) (n : Nat) (h : a<n) (k : n≤b) : 1≤n-a ∧ n-a≤100 ∧ c-n≥100 := by
  unfold fasts at *
  grind

end Talmud.RescueTeacher
