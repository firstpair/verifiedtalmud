import VerifiedTalmud.Catalog

namespace Talmud.SeasonTail
open Catalog

/- SOURCE: Sanhedrin 13a:1–4.
MODELING: Use the explicit dispute over whether the equinox day ends or begins a season. Compare a fixed last day as a separate variable. No reconciliation of conflicting intercalation thresholds is assumed. -/

def newSeason (p : Person) turn (last : Nat) :=
 (p=«rabbi-yehudah-b-ilai» ∧ (turn<last)) ∨ (p=«rabbi-yose-b-chalafta» ∧ (turn≤last))

theorem contrast turn (last : Nat) : newSeason «rabbi-yose-b-chalafta» turn last ∧ ¬newSeason «rabbi-yehudah-b-ilai» turn last ↔ turn=last := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold newSeason; grind

theorem intersection turn (last : Nat) : ¬newSeason «rabbi-yehudah-b-ilai» turn last ∧ ¬newSeason «rabbi-yose-b-chalafta» turn last ↔ last<turn := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold newSeason; grind

end Talmud.SeasonTail
