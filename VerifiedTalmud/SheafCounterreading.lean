import VerifiedTalmud.Catalog

namespace Talmud.SheafCounterreading
open Catalog

/- SOURCE: Bava Metzia 31a:2–3.
MODELING: In Rava’s reply let land and sheaves denote independent grounds for intervention in the flood case. Allow dependent sheaves to count. The argument tests the evidence rather than denying his rule. -/

def evidence (p : Person) (land : Prop) (sheaves : Prop) (obligation : Prop) := p=rava ∧ obligation ∧ (obligation ↔ land ∨ sheaves)

theorem underdetermination (sheaves : Prop) : sheaves → evidence rava True sheaves True ∧ evidence rava False sheaves True := by
  unfold evidence at *
  grind

theorem discriminatingCase (land : Prop) (sheaves : Prop) (obligation : Prop) : evidence rava land sheaves obligation → ¬sheaves → land := by
  unfold evidence at *
  grind

end Talmud.SheafCounterreading
