import VerifiedTalmud.Catalog

namespace Talmud.KetubahTriggers
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 10:1:7.
MODELING: Compare Rav’s alternative triggers with Hiyya’s cumulative condition. Read partPaid as partial payment on the marriage settlement. -/

def eitherCase (p : Person) (partPaid : Prop) (credit : Prop) := p=rav ∧ (partPaid ∨ credit)

def bothCases (p : Person) (partPaid : Prop) (credit : Prop) := p=«rabbi-chiyya» ∧ partPaid ∧ credit

theorem divergence (partPaid : Prop) (credit : Prop) : eitherCase rav partPaid credit ∧ ¬bothCases «rabbi-chiyya» partPaid credit ↔ (partPaid ↔ ¬credit) := by
  unfold eitherCase bothCases at *
  grind

theorem jointAbsence (partPaid : Prop) (credit : Prop) : (eitherCase rav partPaid credit ↔ bothCases «rabbi-chiyya» partPaid credit) → ¬bothCases «rabbi-chiyya» partPaid credit → ¬partPaid ∧ ¬credit := by
  unfold eitherCase bothCases at *
  grind

end Talmud.KetubahTriggers
