import VerifiedTalmud.Catalog

namespace Talmud.ServiceLesson
open Catalog
set_option autoImplicit false

def account (p : Person) (i g : Nat) := p=«rabbi-akiva» ∧ (i>0 ∧ g≥i)

theorem bound (i g : Nat) (x : account «rabbi-akiva» i g) : 1≤g ∧ ¬account «rabbi-akiva» g 0 := by
  unfold account at *
  grind

theorem steps (i g k : Nat) (h : account «rabbi-akiva» i g) (x : k>0) : account «rabbi-akiva» (i+k) (g+k) ∧ g+k>i := by
  unfold account at *
  grind

end Talmud.ServiceLesson
