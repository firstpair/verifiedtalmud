import VerifiedTalmud.Catalog

namespace Talmud.SixthMonth
open Catalog
set_option autoImplicit false

def timing (p : Person) (d e : Nat) (c : Prop) := p=«shmuel-(amora)» ∧ ((c → d≤e) ∧ (d<e → ¬c))

theorem boundary (d e : Nat) (x : timing «shmuel-(amora)» d e True) : d=e ∧ ¬(e<d) := by
  unfold timing at *
  grind

theorem indeterminacy (d e k : Nat) (x : timing «shmuel-(amora)» d e True) (h : 0<k) : ¬timing «shmuel-(amora)» (d+k) e True ∧ timing «shmuel-(amora)» d e False := by
  unfold timing at *
  grind

end Talmud.SixthMonth
