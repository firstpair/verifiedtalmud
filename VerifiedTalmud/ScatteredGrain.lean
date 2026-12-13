import VerifiedTalmud.Catalog
/-! 21a:13–18. Encode Jeremiah’s questions as a test of competing explanations, without deciding the unresolved law. Each observation is classified by effort and value as characterized in the questions. -/
namespace Talmud.ScatteredGrain
open Catalog

inductive Reason where | effort | value deriving DecidableEq
open Reason
def leaves (inquirer : Person) (reason : Reason) (hard cheap : Prop) :=
  inquirer = «rabbi-yirmeyah» ∧ ((reason = effort ∧ hard) ∨ (reason = value ∧ cheap))

theorem agreement (h c : Prop) :
    (leaves «rabbi-yirmeyah» effort h c ↔ leaves «rabbi-yirmeyah» value h c) ↔ (h ↔ c) := by
  simp [leaves]

theorem opposingCases (r : Reason) :
    leaves «rabbi-yirmeyah» r False True ↔ ¬ leaves «rabbi-yirmeyah» r True False := by
  cases r <;> unfold leaves <;> decide

theorem baseInsufficient : leaves «rabbi-yirmeyah» effort True True ∧ leaves «rabbi-yirmeyah» value True True ∧
    leaves «rabbi-yirmeyah» effort True False ∧ ¬ leaves «rabbi-yirmeyah» value True False := by
  unfold leaves
  decide

end Talmud.ScatteredGrain
