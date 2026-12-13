import VerifiedTalmud.Catalog

namespace Talmud.DoubtfulClaims
open Catalog

/- SOURCE: Bava Metzia 100a:14–16.
MODELING: Test Rava’s reading of the first clause as another pair of uncertain claims against the alternative definite pair. Do not decide mixed claims. -/

def doubtfulClaims (p : Person) (leftCertain : Prop) (rightCertain : Prop) := p=rava ∧ (¬leftCertain ∧ ¬rightCertain)

theorem criterion (leftCertain : Prop) (rightCertain : Prop) (h : leftCertain ↔ rightCertain) : ¬doubtfulClaims rava leftCertain rightCertain ↔ leftCertain ∧ rightCertain := by
  unfold doubtfulClaims at *
  grind

theorem consequence (leftCertain : Prop) (rightCertain : Prop) : ¬doubtfulClaims rava leftCertain rightCertain ∧ ¬doubtfulClaims rava (¬leftCertain) (¬rightCertain) ↔ (leftCertain ↔ ¬rightCertain) := by
  unfold doubtfulClaims at *
  grind

end Talmud.DoubtfulClaims
