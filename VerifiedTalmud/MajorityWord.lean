import VerifiedTalmud.Catalog

namespace Talmud.MajorityWord
open Catalog
set_option autoImplicit false

def major (p : Person) (n o : Nat) := p=«ravin» ∧ (o≤n ∧ 2*o<n)

theorem compatible (n : Nat) : major «ravin» n 4 ↔ 9≤n := by
  unfold major at *
  grind

theorem limit (n o : Nat) (x : major «ravin» n o) (h : 4≤o) : n-o≥5 ∧ n-o<n := by
  unfold major at *
  grind

end Talmud.MajorityWord
