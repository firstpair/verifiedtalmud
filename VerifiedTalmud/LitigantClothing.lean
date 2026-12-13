import VerifiedTalmud.Catalog

namespace Talmud.LitigantClothing
open Catalog
set_option autoImplicit false

def matchDress (p : Person) (a b u v : Nat) := p=«rabbi-yishmael-b-elisha» ∧ ((u=b ∧ v=b) ∨ (u=a ∧ v=a))

theorem outcome (a b u v : Nat) (x : matchDress «rabbi-yishmael-b-elisha» a b u v) : u=v ∧ (u=a ∨ v=b) := by
  unfold matchDress at *
  grind

theorem distinct (a b u v : Nat) (x : matchDress «rabbi-yishmael-b-elisha» a b u v) (h : a≠b) : (u≠a ↔ v=b) ∧ (u=a ↔ v≠b) := by
  unfold matchDress at *
  grind

end Talmud.LitigantClothing
