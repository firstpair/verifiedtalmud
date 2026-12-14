import VerifiedTalmud.Catalog

namespace Talmud.EtrogGrowthAttribution
open Catalog
set_option autoImplicit false

def sixth (p : Person) (a b n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (0<a ∧ a≤b ∧ n=b)

theorem growth (a b n : Nat) (h : sixth «rabbi-yochanan-b-napacha» a b n) (k : a<b) : n>a ∧ n-a=b-a := by
  unfold sixth at *
  grind

theorem continueGrowth (a b n d : Nat) (h : sixth «rabbi-yochanan-b-napacha» a b n) : sixth «rabbi-yochanan-b-napacha» a (b+d) (n+d) ∧ (0<d → ¬sixth «rabbi-yochanan-b-napacha» a (b+d) n) := by
  unfold sixth at *
  grind

end Talmud.EtrogGrowthAttribution
