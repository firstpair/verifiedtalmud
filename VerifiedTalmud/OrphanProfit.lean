import VerifiedTalmud.Catalog

namespace Talmud.OrphanProfit
open Catalog
set_option autoImplicit false

def investment (p : Person) (r g o l : Nat) := p=«bar-zemina» ∧ (g+o=r ∧ l=0)

theorem share (r g o l : Nat) (x : investment «bar-zemina» r g o l) (y : 0<g) : o<r ∧ l=0 := by
  unfold investment at *
  grind

theorem risk (r g o l : Nat) (x : investment «bar-zemina» r g o l) (k : Nat) : investment «bar-zemina» (r+k) (g+k) o (l+k) ↔ k=0 := by
  unfold investment at *
  grind

end Talmud.OrphanProfit
