import VerifiedTalmud.Catalog

namespace Talmud.SilentPurpose
open Catalog

/- SOURCE: Nedarim 78b:4–5.
MODELING: Rava’s challenge depends on extending the baraita’s silence beyond ordinary silence. Model only whether the case is applicable to Hanina’s proposed delay, not the final ruling. -/

def challenges (p : Person) (includesPurpose : Prop) (day : Nat) := p=rava ∧ includesPurpose ∧ 1≤day ∧ day≤10

theorem gap (d : Nat) : challenges rava True d ∧ ¬challenges rava False d ↔ 0<d ∧ d≤10 := by
  unfold challenges at *
  grind

theorem edge (a : Prop) (n : Nat) : challenges rava a n ∧ ¬challenges rava a (n+1) ↔ a ∧ n=10 := by
  unfold challenges at *
  grind

end Talmud.SilentPurpose
