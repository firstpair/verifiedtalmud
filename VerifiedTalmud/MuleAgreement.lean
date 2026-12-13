import VerifiedTalmud.Catalog

namespace Talmud.MuleAgreement
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 8:3:8.
MODELING: Treat the paired mixed ancestry described in Rav's report as a specific exception, assuming the agreement is on exclusion by analogy with the following comparison. Contrast a hypothetical blanket permission. Restrict to this pair and avoid identifying other hybrids by appearance. -/

def agreement (p : Person) (exceptional : Prop) (permitted : Prop) := p=rav ∧ (exceptional → ¬permitted)

def blanket (hybrid : Prop) (permitted : Prop) := hybrid → permitted

theorem necessaryDistinction (hybrid : Prop) (exceptional : Prop) (permitted : Prop) : agreement rav exceptional permitted → blanket hybrid permitted → exceptional → ¬hybrid := by
  unfold agreement blanket at *
  grind

theorem restrictedScope (hybrid : Prop) (exceptional : Prop) (permitted : Prop) : agreement rav exceptional permitted → exceptional → hybrid → ¬blanket hybrid permitted ∧ (hybrid ∧ ¬exceptional → permitted) := by
  unfold agreement blanket at *
  grind

end Talmud.MuleAgreement
