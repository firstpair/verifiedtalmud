import VerifiedTalmud.Catalog

namespace Talmud.ThirtyDayObjection
open Catalog

/- SOURCE: Yevamot 111b:19–21.
MODELING: Compare Meir’s thirty-day rule in the cited baraita with Yose’s seclusion test. Count completed days with zero denoting immediate objection and thirty denoting expiration. -/

def thirtyDayObjection (p : Person) (days : Nat) (secluded : Prop) :=
 (p=«rabbi-meir» ∧ (days<30)) ∨ (p=«rabbi-yose-b-chalafta» ∧ (¬secluded ∨ days=0))

theorem contrast (days : Nat) (secluded : Prop) : thirtyDayObjection «rabbi-meir» days secluded ∧ ¬thirtyDayObjection «rabbi-yose-b-chalafta» days secluded ↔ secluded ∧ 0<days ∧ days<30 := by
  have ne : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold thirtyDayObjection; grind

theorem intersection (days : Nat) (secluded : Prop) : thirtyDayObjection «rabbi-yose-b-chalafta» days secluded ∧ ¬thirtyDayObjection «rabbi-meir» days secluded ↔ ¬secluded ∧ 30≤days := by
  have ne : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold thirtyDayObjection; grind

end Talmud.ThirtyDayObjection
