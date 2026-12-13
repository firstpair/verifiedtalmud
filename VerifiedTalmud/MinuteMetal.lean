import VerifiedTalmud.Catalog

namespace Talmud.MinuteMetal
open Catalog

/- SOURCE: Shabbat 90a:8.
MODELING: Shimon ben Elazar’s useful-small-item rationale. Contrast an any-positive-quantity test with a hypothetical fixed minimum use in discrete units. -/

def anyAmount (amount : Nat) := 0<amount

def utility (p : Person) (amount : Nat) (minimum : Nat) := p=«rabbi-shimon-b-elazar» ∧ minimum≤amount

theorem gap (amount : Nat) (minimum : Nat) : anyAmount amount ∧ ¬utility «rabbi-shimon-b-elazar» amount minimum ↔ 1≤amount ∧ amount<minimum := by
  unfold anyAmount utility at *
  grind

theorem leastUnit (amount : Nat) (minimum : Nat) : 0<minimum → utility «rabbi-shimon-b-elazar» 1 minimum → minimum=1 ∧ (anyAmount amount ↔ utility «rabbi-shimon-b-elazar» amount minimum) := by
  unfold anyAmount utility at *
  grind

end Talmud.MinuteMetal
