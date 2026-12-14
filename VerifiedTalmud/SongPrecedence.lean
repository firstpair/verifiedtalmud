import VerifiedTalmud.Catalog

namespace Talmud.SongPrecedence
open Catalog
set_option autoImplicit false

def orderFor (p : Person) (d : Prop) (i s : Nat) := p=«king-david» ∧ ((d ∧ i<s) ∨ (¬d ∧ s<i))

theorem recover (d e : Prop) (i s : Nat) (x : orderFor «king-david» d i s) (y : orderFor «king-david» e i s) : (d ↔ e) ∧ i≠s := by
  unfold orderFor at *
  grind

theorem reverse (d : Prop) (i s : Nat) (x : orderFor «king-david» d i s) : orderFor «king-david» (¬d) s i ∧ ¬orderFor «king-david» d s i := by
  unfold orderFor at *
  grind

end Talmud.SongPrecedence
