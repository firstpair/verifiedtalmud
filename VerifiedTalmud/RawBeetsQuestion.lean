import VerifiedTalmud.Catalog

namespace Talmud.RawBeetsQuestion
open Catalog

/- SOURCE: Eruvin 28b:24.
MODELING: Formalize the objection from Hisda as a textual argument concerning eruv eligibility only. Both linking premises remain assumptions. -/

def objection (p : Person) (adverse : Prop) := p=«rav-chisda» ∧ adverse

def premises (adverse : Prop) (fit : Prop) (eligible : Prop) := (adverse → ¬fit) ∧ (eligible → fit)

theorem tension (adverse : Prop) (fit : Prop) (eligible : Prop) : objection «rav-chisda» adverse → premises adverse fit eligible → ¬eligible := by
  unfold objection premises at *
  grind

theorem premiseDiagnosis (adverse : Prop) (fit : Prop) (eligible : Prop) : objection «rav-chisda» adverse → eligible → ((adverse → ¬fit) ↔ ¬(eligible → fit)) := by
  unfold objection at *
  grind

end Talmud.RawBeetsQuestion
