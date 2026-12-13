import VerifiedTalmud.Catalog

namespace Talmud.SheepWealth
open Catalog
set_option autoImplicit false

def flock (p : Person) (n o k : Nat) := p=«shmuel-(amora)» ∧ (n=o+k)

theorem attribution (n o k : Nat) (x : flock «shmuel-(amora)» n o k) : (k=n ↔ o=0) ∧ (0<k ↔ o<n) := by
  unfold flock at *
  grind

theorem minimum (n o k b : Nat) (x : flock «shmuel-(amora)» n o k) (h : o≤b) : n-b≤k ∧ flock «shmuel-(amora)» n (min n b) (n-b) := by
  unfold flock at *
  grind

end Talmud.SheepWealth
