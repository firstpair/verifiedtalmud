import VerifiedTalmud.Catalog

namespace Talmud.UntithedMeasure
open Catalog
set_option autoImplicit false

def threshold (p : Person) (n : Nat) := p=«shimon-bar-yochai» ∧ (0<n)

theorem split (n o : Nat) : (threshold «shimon-bar-yochai» n ∧ ¬o≤n) ↔ 1≤n ∧ n<o := by
  unfold threshold at *
  grind

theorem whole (n o : Nat) (x : threshold «shimon-bar-yochai» n) (h : n<o) (k : Nat) : (o≤n+k ↔ o-n≤k) ∧ 0<o-n ∧ threshold «shimon-bar-yochai» (n+k) := by
  unfold threshold at *
  grind

end Talmud.UntithedMeasure
