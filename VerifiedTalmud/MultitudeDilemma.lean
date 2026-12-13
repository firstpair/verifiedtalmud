import VerifiedTalmud.Catalog

namespace Talmud.MultitudeDilemma
open Catalog

/- SOURCE: Bava Metzia 24a:6–9.
MODELING: Compare two candidate readings of Shimon ben Elazar in a crowded place. Resident denotes the Jewish group. Ties are outside both majority readings. No resolution assumed. -/

def scope (p : Person) (resident : Nat) (other : Nat) (broad : Prop) := p=«rabbi-shimon-b-elazar» ∧ (resident<other ∨ broad ∧ other<resident)

theorem diagnosticMajority (resident : Nat) (other : Nat) : scope «rabbi-shimon-b-elazar» resident other True ∧ ¬scope «rabbi-shimon-b-elazar» resident other False ↔ resident>other := by
  unfold scope at *
  grind

theorem reversingMajority (resident : Nat) (other : Nat) (extra : Nat) : resident>other → (scope «rabbi-shimon-b-elazar» resident (other+extra) False ↔ resident-other<extra) := by
  unfold scope at *
  grind

end Talmud.MultitudeDilemma
