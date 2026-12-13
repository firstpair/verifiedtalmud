import VerifiedTalmud.Catalog

namespace Talmud.SignerSequence
open Catalog
set_option autoImplicit false

def signers (p : Person) (v d : Nat) (m : Prop) := p=«rabbi-ila-jerusalem» ∧ (v+d=4 ∧ 2≤v ∧ m)

theorem remaining (v d : Nat) (m : Prop) (x : signers «rabbi-ila-jerusalem» v d m) (h : 2≤d) : d=2 ∧ v=2 ∧ m := by
  unfold signers at *
  grind

theorem loss (v d : Nat) (m : Prop) (x : signers «rabbi-ila-jerusalem» v d m) : (signers «rabbi-ila-jerusalem» (v-1) (d+1) m ↔ d<2) ∧ ¬signers «rabbi-ila-jerusalem» v d False := by
  unfold signers at *
  grind

end Talmud.SignerSequence
