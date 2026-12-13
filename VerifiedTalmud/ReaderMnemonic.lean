import VerifiedTalmud.Catalog

namespace Talmud.ReaderMnemonic
open Catalog
set_option autoImplicit false

def readers (k r : Nat) := (k≤3 ∧ r=4+k)

theorem jump (k l r s : Nat) (x : readers k r) (y : readers l s) : (r<s ↔ k<l) ∧ s-r=l-k := by
  unfold readers at *
  grind

theorem recover (k r : Nat) (x : readers k r) : r≤7 ∧ (r=6 ↔ k=2) ∧ (r=7 ↔ k=3) := by
  unfold readers at *
  grind

end Talmud.ReaderMnemonic
