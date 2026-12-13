import VerifiedTalmud.Catalog

namespace Talmud.EarlySanctity
open Catalog
set_option autoImplicit false

def stages (p : Person) (s t r : Nat) := p=«shimon-bar-yochai» ∧ (s<t ∧ t≤r)

theorem interval (s t r : Nat) (x : stages «shimon-bar-yochai» s t r) : s<r ∧ r-s=(t-s)+(r-t) := by
  unfold stages at *
  grind

theorem window (s t r k : Nat) (x : stages «shimon-bar-yochai» s t r) : (stages «shimon-bar-yochai» (s+k) t r ↔ k<t-s) ∧ ¬stages «shimon-bar-yochai» t t r := by
  unfold stages at *
  grind

end Talmud.EarlySanctity
