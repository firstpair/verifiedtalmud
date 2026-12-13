import VerifiedTalmud.Catalog

namespace Talmud.UnfixedProceeds
open Catalog
set_option autoImplicit false

def collect (authority : Person) (p f u : Nat) := authority=«rabbi-chanina-b-chama» ∧ (u≤f ∧ p>0)

theorem shortfall (p f u : Nat) (x : collect «rabbi-chanina-b-chama» p f u) : (p+u<p+f ↔ u<f) ∧ (p+f)-(p+u)=f-u := by
  unfold collect at *
  grind

theorem shift (p f u k : Nat) (x : collect «rabbi-chanina-b-chama» p f u) : collect «rabbi-chanina-b-chama» (p+k) f u ∧ (p+k+f)-(p+k+u)=(p+f)-(p+u) := by
  unfold collect at *
  grind

end Talmud.UnfixedProceeds
