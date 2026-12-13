import VerifiedTalmud.Catalog

namespace Talmud.UnlawfulTransfer
open Catalog

/- SOURCE: Sanhedrin 7a:18.
MODELING: Limit Yonatan's criticism to a judge who actually transfers from one litigant to another unlawfully. Distinguish an adverse transfer from an unjust one. -/

def wrong (p : Person) (takes : Prop) (awards : Prop) (lawful : Prop) := p=«rabbi-yonatan» ∧ takes ∧ awards ∧ ¬lawful

def adverse (takes : Prop) (awards : Prop) := takes ∧ awards

theorem lawfulAdverseJudgment (takes : Prop) (awards : Prop) (lawful : Prop) : adverse takes awards ∧ ¬wrong «rabbi-yonatan» takes awards lawful ↔ takes ∧ awards ∧ lawful := by
  unfold wrong adverse at *
  grind

theorem effectOfLegalClassification (takes : Prop) (awards : Prop) : ¬(wrong «rabbi-yonatan» takes awards True ↔ wrong «rabbi-yonatan» takes awards False) ↔ adverse takes awards := by
  unfold wrong adverse at *
  grind

end Talmud.UnlawfulTransfer
