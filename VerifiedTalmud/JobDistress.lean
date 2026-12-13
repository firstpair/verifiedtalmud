import VerifiedTalmud.Catalog

namespace Talmud.JobDistress
open Catalog
set_option autoImplicit false

def excuse (p : Person) (u d : Prop) := p=«rava» ∧ (u → d)

theorem cross (u d : Prop) (h : excuse «rava» u d) (b : u) : d ∧ ¬excuse «rava» u False := by
  unfold excuse at *
  grind

theorem contrast (u d v : Prop) (h : excuse «rava» u d) (t : ¬excuse «rava» v d) : ¬u ∧ v ∧ ¬d := by
  unfold excuse at *
  grind

end Talmud.JobDistress
