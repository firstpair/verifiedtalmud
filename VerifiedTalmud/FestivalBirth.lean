import VerifiedTalmud.Catalog

namespace Talmud.FestivalBirth
open Catalog
set_option autoImplicit false

def festival (p : Person) (y f b n : Nat) := p=«rebbi-abba-mari» ∧ (y>0 ∧ f=5 ∧ b=6 ∧ n=y+7)

theorem miss (y f b n : Nat) (x : festival «rebbi-abba-mari» y f b n) : f<b ∧ b+y<n ∧ n-b=y+1 := by
  unfold festival at *
  grind

theorem unique (y f b n k : Nat) (x : festival «rebbi-abba-mari» y f b n) : (f<k ∧ k+y<n ↔ k=b) := by
  unfold festival at *
  grind

end Talmud.FestivalBirth
