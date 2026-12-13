import VerifiedTalmud.Catalog

namespace Talmud.SabbathAccounts
open Catalog

/- SOURCE: Ketubot 5a:1–2.
MODELING: Test Abaye's objection to citing calculations alone as a Sabbath obstacle. Use Rav Hisda's jointly reported allowance as a sufficient condition. Do not decide whether the contemplated expenditure qualifies. -/

def allowance (p : Person) (calculations : Prop) (mitzva : Prop) (permitted : Prop) := p=«rav-chisda» ∧ (calculations ∧ mitzva → permitted)

def blanket (calculations : Prop) (permitted : Prop) := calculations → ¬permitted

theorem refutingTheBlanket (calculations : Prop) (mitzva : Prop) (permitted : Prop) : allowance «rav-chisda» calculations mitzva permitted → calculations → mitzva → ¬blanket calculations permitted := by
  unfold allowance blanket at *
  grind

theorem necessaryDistinction (calculations : Prop) (mitzva : Prop) (permitted : Prop) : blanket calculations permitted → (allowance «rav-chisda» calculations mitzva permitted ↔ ¬(calculations ∧ mitzva)) := by
  unfold allowance blanket at *
  grind

end Talmud.SabbathAccounts
