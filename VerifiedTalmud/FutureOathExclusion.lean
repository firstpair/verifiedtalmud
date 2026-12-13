import VerifiedTalmud.Catalog

namespace Talmud.FutureOathExclusion
open Catalog

/- SOURCE: Temurah 3b:12–13.
MODELING: Model the revised reading in which the last clause follows Akiva, authorship is uniform, and the first clause excludes one of two candidates. Past and future denote exclusions, not actual performances. -/

def uniform (p : Person) (firstAkiva : Prop) (lastAkiva : Prop) (past : Prop) := p=Person.akiva ∧ lastAkiva ∧ (lastAkiva → firstAkiva) ∧ (firstAkiva → ¬past)

def options (past : Prop) (future : Prop) := (past ∨ future) ∧ ¬(past ∧ future)

theorem forcedFutureCase (firstAkiva : Prop) (lastAkiva : Prop) (past : Prop) (future : Prop) : uniform Person.akiva firstAkiva lastAkiva past → options past future → future ∧ ¬past := by
  unfold uniform options at *
  grind

theorem costOfTheOldReading (firstAkiva : Prop) (lastAkiva : Prop) (past : Prop) : lastAkiva → past → ¬((lastAkiva → firstAkiva) ∧ (firstAkiva → ¬past)) := by
  grind

end Talmud.FutureOathExclusion
