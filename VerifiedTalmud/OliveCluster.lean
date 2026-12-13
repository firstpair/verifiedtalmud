import VerifiedTalmud.Catalog

namespace Talmud.OliveCluster
open Catalog
set_option autoImplicit false

def cluster (p : Person) (q o : Nat) (c : Prop) := p=«rav-huna» ∧ c ∧ o≤q

theorem short (q o k : Nat) (c : Prop) (h : q<o) : cluster «rav-huna» (q+k) o c ↔ c ∧ o-q≤k := by
  unfold cluster at *
  grind

theorem missing (q o : Nat) : cluster «rav-huna» q o True ∧ ¬cluster «rav-huna» q o False ↔ o≤q := by
  unfold cluster at *
  grind

end Talmud.OliveCluster
