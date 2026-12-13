import VerifiedTalmud.Catalog

namespace Talmud.FlourQuarters
open Catalog

/- SOURCE: Jerusalem Talmud Challah 3:1:9.
MODELING: The earlier condition dated by Rabbi, in quarter units. Leave its force after instruction open. -/

def condition (p : Person) (quarters : Nat) := p=rabi ∧ quarters<5

theorem crossing (quarters : Nat) (extra : Nat) : condition rabi quarters → (¬condition rabi (quarters+extra) ↔ 5-quarters≤extra) := by
  unfold condition at *
  grind

theorem finalUnit (quarters : Nat) : condition rabi quarters ∧ ¬condition rabi (quarters+1) ↔ quarters=4 := by
  unfold condition at *
  grind

end Talmud.FlourQuarters
