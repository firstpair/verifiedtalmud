import VerifiedTalmud.Catalog

namespace Talmud.TriplePledge
open Catalog
set_option autoImplicit false

def separate (p : Person) (n c o : Nat) := p=«shmuel-(amora)» ∧ (n+c+o=1)

theorem one (n c o : Nat) (x : separate «shmuel-(amora)» n c o) : (n=1 ↔ c+o=0) ∧ (o>0 → n+c=0) := by
  unfold separate at *
  grind

theorem aggregate (n c o : Nat) (x : separate «shmuel-(amora)» n c o) : n+(c+1)+(o+1)=3 ∧ ¬separate «shmuel-(amora)» 0 1 2 := by
  unfold separate at *
  grind

end Talmud.TriplePledge
