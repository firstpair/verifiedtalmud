import VerifiedTalmud.Catalog

namespace Talmud.EarlierMeritsAndCompleteness
open Catalog

/- SOURCE: Nedarim 31b:11.
MODELING: Isolate Rabbi's argument about Abraham. Take earlier observance as present and covenant fulfillment as necessary for the designation, leaving sufficiency open. -/

def history (p : Person) (commands : Prop) (covenant : Prop) (calledComplete : Prop) := p=rabi ∧ commands ∧ (calledComplete → covenant)

def earlier (commands : Prop) (calledComplete : Prop) := commands → calledComplete

theorem earlierMeritsCannotSuffice (commands : Prop) (covenant : Prop) (calledComplete : Prop) : history rabi commands covenant calledComplete → ¬covenant → ¬earlier commands calledComplete ∧ ¬calledComplete := by
  unfold history earlier at *
  grind

theorem noAutomaticConverse (commands : Prop) (covenant : Prop) : commands → covenant → history rabi commands covenant True ∧ history rabi commands covenant False := by
  unfold history at *
  grind

end Talmud.EarlierMeritsAndCompleteness
