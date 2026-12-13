import VerifiedTalmud.Catalog

namespace Talmud.OnVisitors
open Catalog
set_option autoImplicit false

/- Count visitors who reach the household and how many turn back.
   Do not infer that any would have persuaded On to join them. -/
def blocked (subject : Person) (visits returns : Nat) :=
  subject = «on-the-son-of-pelet» ∧ visits = returns

theorem all_groups (a b c d : Nat) (h : b≤a) (k : d≤c) :
    blocked «on-the-son-of-pelet» (a+c) (b+d) ↔
    blocked «on-the-son-of-pelet» a b ∧ blocked «on-the-son-of-pelet» c d := by
  simp [blocked]
  omega

theorem converse_fails (n : Nat) (h : 0<n) :
    ∃ turned persuaded : Nat, turned ≤ n ∧ persuaded ≤ n-turned ∧
       persuaded = 0 ∧ ¬blocked «on-the-son-of-pelet» n turned := by
  exact ⟨0,0,by simp [blocked]; omega⟩

end Talmud.OnVisitors
