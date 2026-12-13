import VerifiedTalmud.Catalog

namespace Talmud.BarrelInvitation
open Catalog
set_option autoImplicit false

def timing (p : Person) (i c : Nat) (a s : Prop) := p=«rabbi-yose-b-yehudah» ∧ ((s ↔ i<c ∧ ¬a))

theorem dispute (i c : Nat) (a s : Prop) (h : timing «rabbi-yose-b-yehudah» i c a s) : (i<c ∧ ¬s) ↔ (i<c ∧ a) := by
  unfold timing at *
  grind

theorem lateInvite (i c : Nat) (a s : Prop) (h : timing «rabbi-yose-b-yehudah» i c a s) (x : c≤i) : ¬s ∧ ¬(i<c) := by
  unfold timing at *
  grind

end Talmud.BarrelInvitation
