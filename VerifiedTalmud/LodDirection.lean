import VerifiedTalmud.Catalog

namespace Talmud.LodDirection
open Catalog
set_option autoImplicit false

def service (p : Person) (a b : Nat) (r : Prop) := p=«rabbi-yose-b-chanina» ∧ ((r ↔ a≠b))

theorem change (a b c : Nat) (r s : Prop) (x : service «rabbi-yose-b-chanina» a b r) (y : service «rabbi-yose-b-chanina» a c s) (q : ¬(r ↔ s)) : b≠c ∧ (a=b ∨ a=c) := by
  unfold service at *
  grind

theorem chain (a b c : Nat) (x : service «rabbi-yose-b-chanina» a b False) (y : service «rabbi-yose-b-chanina» b c True) : service «rabbi-yose-b-chanina» a c True ∧ ¬service «rabbi-yose-b-chanina» c a False := by
  unfold service at *
  grind

end Talmud.LodDirection
