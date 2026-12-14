import VerifiedTalmud.Catalog

namespace Talmud.StrengthOfDisagreement
open Catalog

/- SOURCE: Chullin 15b:11–12.
MODELING: Abstract only the temporal logic of Rabbi and Hiyya's disagreement. Assume prospective validity entails retrospective validity. -/

def strictRule (p : Person) (retrospective : Prop) := p=rabi ∧ ¬retrospective

def strong (p : Person) (prospective : Prop) := p=«rabbi-chiyya» ∧ prospective

def coherent (prospective : Prop) (retrospective : Prop) := prospective → retrospective

theorem broaderResult (prospective : Prop) (retrospective : Prop) : coherent prospective retrospective → strong «rabbi-chiyya» prospective → ¬strictRule rabi retrospective := by
  unfold strictRule strong coherent at *
  grind

theorem insufficientConverse (prospective : Prop) (retrospective : Prop) : ¬strictRule rabi retrospective ∧ ¬strong «rabbi-chiyya» prospective ↔ retrospective ∧ ¬prospective := by
  unfold strictRule strong at *
  grind

end Talmud.StrengthOfDisagreement
