import VerifiedTalmud.Catalog

namespace Talmud.CountedLamb
open Catalog

/- SOURCE: Bekhorot 59b:11.
MODELING: In the baraita supporting Rava, five were already counted. Counted and waiting are survivors of each group after one loss. Keep the five count positions even if a counted animal is lost. -/

def state (p : Person) (counted : Nat) (waiting : Nat) (lostCounted : Prop) := p=rava ∧ (lostCounted → counted=4 ∧ waiting=5) ∧ (¬lostCounted → counted=5 ∧ waiting=4)

theorem fixedSurvivors (counted : Nat) (waiting : Nat) (lostCounted : Prop) : state rava counted waiting lostCounted → counted+waiting=9 ∧ (counted<waiting ↔ lostCounted) := by
  unfold state
  by_cases h : lostCounted <;> grind

theorem completedSequence (counted : Nat) (waiting : Nat) (lostCounted : Prop) : state rava counted waiting lostCounted → (10≤5+waiting ↔ lostCounted) := by
  unfold state at *
  grind

end Talmud.CountedLamb
