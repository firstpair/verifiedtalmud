import VerifiedTalmud.Catalog

namespace Talmud.BarleyPossession
open Catalog
set_option autoImplicit false

def claim (p : Person) (v d : Nat) (g : Prop) := p=«avuha-di-shmuel» ∧ (g ∧ d≤v)

theorem aggregate (v a b : Nat) (g : Prop) (h : claim «avuha-di-shmuel» v (a+b) g) : claim «avuha-di-shmuel» v a g ∧ claim «avuha-di-shmuel» v b g := by
  unfold claim at *
  grind

theorem excess : claim «avuha-di-shmuel» 5 3 True ∧ ¬claim «avuha-di-shmuel» 5 (3+3) True ∧ ¬claim «avuha-di-shmuel» 5 3 False := by
  unfold claim at *
  grind

end Talmud.BarleyPossession
