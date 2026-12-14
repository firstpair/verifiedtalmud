import VerifiedTalmud.Catalog

namespace Talmud.SamsonSpan
open Catalog

/- SOURCE: Sotah 10a:5.
MODELING: Compare the tradition of at least sixty cubits with the narrative statement of exact breadth. Assume for the inference that the span covers the gate. This is a textual geometry exercise. -/

def support (p : Person) (gate : Nat) (span : Nat) := p=«samson» ∧ 60≤gate ∧ gate≤span

theorem equalityCase (gate : Nat) (span : Nat) : support «samson» gate span → span≤60 → span=60 ∧ gate=60 := by
  unfold support at *
  grind

theorem boundAlone  : ∀ n : Nat, support «samson» 60 (61+n) ∧ 60<61+n := by
  unfold support at *
  grind

end Talmud.SamsonSpan
