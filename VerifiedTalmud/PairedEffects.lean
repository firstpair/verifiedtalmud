import VerifiedTalmud.Catalog

namespace Talmud.PairedEffects
open Catalog
set_option autoImplicit false

def counts (p : Person) (a b n : Nat) := p=«rabbi-shimon-b-elazar» ∧ (a=1 ∧ b=1 ∧ n=a+b)

theorem consequence (a b n : Nat) (h : counts «rabbi-shimon-b-elazar» a b n) : n=2 ∧ a<n ∧ b<n := by
  unfold counts at *
  grind

theorem aggregate (a b n : Nat) (h : counts «rabbi-shimon-b-elazar» a b n) : n-1=a ∧ n-1=b ∧ ¬counts «rabbi-shimon-b-elazar» a b 1 := by
  unfold counts at *
  grind

end Talmud.PairedEffects
