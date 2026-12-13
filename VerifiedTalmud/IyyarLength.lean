import VerifiedTalmud.Catalog

namespace Talmud.IyyarLength
open Catalog
set_option autoImplicit false

def calendar (p : Person) (n d : Nat) := p=«rabbi-yose-b-chalafta» ∧ ((n=29 ∨ n=30) ∧ d=n % 7)

theorem choice (n d : Nat) (x : calendar «rabbi-yose-b-chalafta» n d) : (d=1 ↔ n=29) ∧ (d=2 ↔ n=30) := by
  unfold calendar at *
  grind

theorem sensitivity (n d k : Nat) (x : calendar «rabbi-yose-b-chalafta» n d) (h : d=1) : (calendar «rabbi-yose-b-chalafta» (n+k) 2 ↔ k=1) ∧ ¬calendar «rabbi-yose-b-chalafta» (n+k) 0 := by
  unfold calendar at *
  grind

end Talmud.IyyarLength
