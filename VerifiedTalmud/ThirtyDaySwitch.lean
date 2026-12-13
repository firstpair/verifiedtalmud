import VerifiedTalmud.Catalog

namespace Talmud.ThirtyDaySwitch
open Catalog

/- SOURCE: Nedarim 29a:3–5.
MODELING: Track Abaye’s proposed change after thirty completed days. His objection assumes inherent dedication. The monetary-value reply limits that premise. -/

def objection (p : Person) (inherent : Prop) (days : Nat) := p=abaye ∧ inherent ∧ 30≤days

theorem edge (a : Prop) (n : Nat) : ¬objection abaye a n ∧ objection abaye a (n+1) ↔ a ∧ n=29 := by
  unfold objection at *
  grind

theorem gap (n : Nat) : objection abaye True n ∧ ¬objection abaye False n ↔ n≥30 := by
  unfold objection at *
  grind

end Talmud.ThirtyDaySwitch
