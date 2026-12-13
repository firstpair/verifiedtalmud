import VerifiedTalmud.Catalog

namespace Talmud.AlternatingPossession
open Catalog

/- SOURCE: Bava Batra 29b:3–5.
MODELING: Rami and Ukva alternate use in the undocumented case. Leave the initial user unspecified. Test Rava’s reasoning about individual continuity over any three years. The publicity exception for a written partnership is separate. -/

def active (first p : Person) (year : Nat) :=
  if year%2=0 then first=p else first≠p

theorem switch (a : Person) (n : Nat) : active a «rami-b-hama» (n+1) ↔ ¬active a «rami-b-hama» n := by
  unfold active; split <;> split <;> grind

theorem three (a : Person) (n : Nat) : ¬(active a «rami-b-hama» n ∧ active a «rami-b-hama» (n+1) ∧ active a «rami-b-hama» (n+2)) := by
  rw [switch a n]; grind

end Talmud.AlternatingPossession
