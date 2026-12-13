import VerifiedTalmud.Catalog

namespace Talmud.MoabVote
open Catalog
set_option autoImplicit false

def tithes (p : Person) (a m : Prop) := p=«rabbi-yose-b-dormasqit» ∧ (a ∧ m)

theorem single (a m : Prop) (x : tithes «rabbi-yose-b-dormasqit» a m) (r : Prop) (k : r → ¬a ∨ ¬m) : ¬r := by
  unfold tithes at *
  grind

theorem scope (a m t : Prop) (x : tithes «rabbi-yose-b-dormasqit» a m) : (a ∧ m ∧ t ↔ t) ∧ ¬(¬a ∨ ¬m) := by
  unfold tithes at *
  grind

end Talmud.MoabVote
