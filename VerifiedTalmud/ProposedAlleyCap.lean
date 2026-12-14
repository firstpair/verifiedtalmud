import VerifiedTalmud.Catalog

namespace Talmud.ProposedAlleyCap
open Catalog

/- SOURCE: Eruvin 10a:11–14.
MODELING: Use thirds of a cubit. Compare the ten-cubit rule with the proposed ceiling under Yehuda. The ceiling is challenged, not settled. -/

def ordinary (width : Nat) := width≤30

def proposal (p : Person) (width : Nat) := p=«rabbi-yehudah-b-ilai» ∧ width≤40

theorem extraRange (width : Nat) : proposal «rabbi-yehudah-b-ilai» width ∧ ¬ordinary width ↔ 31≤width ∧ width≤40 := by
  unfold ordinary proposal at *
  grind

theorem whatTheReversalMustChange (width : Nat) : 40<width → ∀ n : Nat, ordinary (width-n) → 11≤n := by
  unfold ordinary at *
  grind

end Talmud.ProposedAlleyCap
