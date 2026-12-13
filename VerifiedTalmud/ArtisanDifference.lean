import VerifiedTalmud.Catalog

namespace Talmud.ArtisanDifference
open Catalog
set_option autoImplicit false

def lost (p : Person) (c a l : Nat) := p=«shmuel-(amora)» ∧ a≤c ∧ l+a=c

theorem raise (c a l k : Nat) (x : lost «shmuel-(amora)» c a l) : lost «shmuel-(amora)» c (a+k) (l-k) ↔ k≤l := by
  unfold lost at *
  grind

theorem ratio (c a l : Nat) (x : lost «shmuel-(amora)» c a l) : l=a ↔ c=2*a := by
  unfold lost at *
  grind

end Talmud.ArtisanDifference
