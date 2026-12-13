import VerifiedTalmud.Catalog

namespace Talmud.DifferentLessons
open Catalog

/- SOURCE: Zevachim 30b:10–12.
MODELING: Rabbi explains different access to the pair of formulations. Compare directly taught versions against a two-version record, without resolving textual priority. -/

def lesson (p : Person) (heard : Nat) (reported : Nat) (gap : Nat) := p=rabi ∧ reported=2 ∧ 1≤heard ∧ heard+gap=reported

theorem onlyPossibleDeficit (heard : Nat) (reported : Nat) (gap : Nat) : lesson rabi heard reported gap → (0<gap ↔ heard=1 ∧ gap=1) := by
  unfold lesson at *
  grind

theorem comparingPupils (heard : Nat) (other gap gapOther : Nat) : lesson rabi heard 2 gap → lesson rabi other 2 gapOther → gapOther<gap → heard=1 ∧ other=2 := by
  unfold lesson at *
  grind

end Talmud.DifferentLessons
