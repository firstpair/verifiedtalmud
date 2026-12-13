import VerifiedTalmud.Catalog

namespace Talmud.DeedsComparison
open Catalog
set_option autoImplicit false

def ordering (p : Person) (c h y : Nat) := p=«rabi» ∧ (h<c ∧ ¬y<c)

theorem indirect (c h y : Nat) (a : ordering «rabi» c h y) : h<y ∧ h+1≤c := by
  unfold ordering at *
  grind

theorem tie : ordering «rabi» 1 0 1 ∧ ordering «rabi» 1 0 2 := by
  unfold ordering at *
  grind

end Talmud.DeedsComparison
