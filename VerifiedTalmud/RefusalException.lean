import VerifiedTalmud.Catalog

namespace Talmud.RefusalException
open Catalog
set_option autoImplicit false

def permit (e b : Nat) (r : Prop) := (e<b ∧ ¬r)

theorem timing (e b : Nat) : (permit e b False ∧ ¬permit e b True) ↔ e<b := by
  unfold permit at *
  grind

theorem delay (e b k : Nat) (x : permit e b False) : permit (e+k) b False ↔ k<b-e := by
  unfold permit at *
  grind

end Talmud.RefusalException
