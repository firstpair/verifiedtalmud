import VerifiedTalmud.Catalog

namespace Talmud.IdolRevocation
open Catalog
set_option autoImplicit false

inductive Reading where
  | gentileOnly | jewishOnly | both
def revoked (p : Person) (r : Reading) (jewish : Prop) :=
  match r with
  | .gentileOnly => jewish ∨ p = «rabi»
  | .jewishOnly => jewish ∧ p = «rabi»
  | .both => p = «rabi»

theorem denial (r : Reading) (j : Prop) :
    ¬revoked «rabi» r j ↔ r = .jewishOnly ∧ ¬j := by
  cases r <;> simp [revoked]

theorem separate (r : Reading) (q : Person) (h : q ≠ «rabi») :
    (revoked «rabi» r False ∧ ¬revoked q r True) ↔ r = .both := by
  cases r <;> simp [revoked, h]

end Talmud.IdolRevocation
