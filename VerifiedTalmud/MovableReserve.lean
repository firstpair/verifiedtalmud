import VerifiedTalmud.Catalog

namespace Talmud.MovableReserve
open Catalog
set_option autoImplicit false

def reserve (p : Person) (l m : Nat) (s : Prop) := p=«rabbi-yirmeyah» ∧ (l+m>0 ∧ (s ↔ l>0))

theorem movables (l m : Nat) (s : Prop) (x : reserve «rabbi-yirmeyah» l m s) : (¬s ↔ l=0) ∧ (¬s → m>0) := by
  unfold reserve at *
  grind

theorem addition (l m k : Nat) (s : Prop) (x : reserve «rabbi-yirmeyah» l m s) : reserve «rabbi-yirmeyah» l (m+k) s ∧ reserve «rabbi-yirmeyah» (l+1) m True := by
  unfold reserve at *
  grind

end Talmud.MovableReserve
