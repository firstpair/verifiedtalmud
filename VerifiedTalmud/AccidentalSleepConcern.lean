import VerifiedTalmud.Catalog

namespace Talmud.AccidentalSleepConcern
open Catalog

/- SOURCE: Sukkah 26a:11–12.
MODELING: Rav Ashi explains the sleep restriction by risk of continued sleep. Model the initial response to Abaye's comparison as removing that risk with supervision. Do not decide later objections. -/

def concern (p : Person) (casual : Prop) (risk : Prop) := p=«rav-ashi» ∧ casual ∧ risk

def guard (guarded : Prop) (risk : Prop) := guarded → ¬risk

theorem noTransfer (casual : Prop) (guarded : Prop) (risk : Prop) : guard guarded risk → guarded → ¬concern «rav-ashi» casual risk := by
  unfold concern guard at *
  grind

theorem missingConverse (casual : Prop) (guarded : Prop) (risk : Prop) : casual → guard guarded risk → (concern «rav-ashi» casual risk → ¬guarded) ∧ (guard False False ∧ ¬concern «rav-ashi» casual False) := by
  unfold concern guard at *
  grind

end Talmud.AccidentalSleepConcern
