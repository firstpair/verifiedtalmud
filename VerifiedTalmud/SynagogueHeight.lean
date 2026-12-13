import VerifiedTalmud.Catalog

namespace Talmud.SynagogueHeight
open Catalog
set_option autoImplicit false

def cause (p : Person) (r s : Nat) (d c : Prop) := p=«rav-ashi» ∧ ((s<r → c) ∧ (c → d))

theorem answer (r s : Nat) (d c : Prop) (x : cause «rav-ashi» r s d c) (a : ¬c) : r≤s ∧ cause «rav-ashi» r s True c := by
  unfold cause at *
  grind

theorem otherCause (r s : Nat) (d c : Prop) (x : cause «rav-ashi» r s d c) (a : ¬d) : ¬c ∧ r≤s := by
  unfold cause at *
  grind

end Talmud.SynagogueHeight
