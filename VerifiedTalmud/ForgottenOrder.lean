import VerifiedTalmud.Catalog

namespace Talmud.ForgottenOrder
open Catalog
set_option autoImplicit false

def order (p : Person) (s u : Nat) := p=«rabbi-yonah» ∧ (s<u)

theorem interval (s u : Nat) (x : order «rabbi-yonah» s u) : ∃ n, s≤n ∧ n<u := by
  exact ⟨s,Nat.le_refl _,x.2⟩

theorem reverse (s u : Nat) (x : order «rabbi-yonah» s u) (n : Nat) (a : u≤n) : s<n ∧ ¬ order «rabbi-yonah» u s ∧ ¬(n<s) := by
  unfold order at *
  grind

end Talmud.ForgottenOrder
