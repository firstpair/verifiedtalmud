import VerifiedTalmud.Catalog

namespace Talmud.LunarEnvelope
open Catalog
set_option autoImplicit false

def days (p : Person) (n : Nat) := p=«shmuel-(amora)» ∧ (352≤n ∧ n≤356)

theorem deviation (n : Nat) (x : days «shmuel-(amora)» n) : n-354+ (354-n)≤2 ∧ days «shmuel-(amora)» (708-n) := by
  unfold days at *
  grind

theorem maximum (n m : Nat) (x : days «shmuel-(amora)» n) (y : days «shmuel-(amora)» m) : n≤m+4 ∧ (n=m+4 ↔ n=356 ∧ m=352) := by
  unfold days at *
  grind

end Talmud.LunarEnvelope
