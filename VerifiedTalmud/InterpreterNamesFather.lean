import VerifiedTalmud.Catalog

namespace Talmud.InterpreterNamesFather
open Catalog

/- SOURCE: Kiddushin 31b:13.
MODELING: Use the distinction illustrated by Mar son of Ashi. On a close relation assume the sage uses an honorific while the interpreter supplies the personal name. -/

def practice (p : Person) (father : Prop) (teacher : Prop) (sageNames : Prop) (interpreterNames : Prop) := p=«mar-b-rav-ashi» ∧ (father ∨ teacher → ¬sageNames ∧ interpreterNames)

theorem divergentDiction (father : Prop) (teacher : Prop) (sageNames : Prop) (interpreterNames : Prop) : practice «mar-b-rav-ashi» father teacher sageNames interpreterNames → father → ¬(sageNames ↔ interpreterNames) := by
  unfold practice at *
  grind

theorem limitsOfAgreement (father : Prop) (teacher : Prop) (sageNames : Prop) (interpreterNames : Prop) : practice «mar-b-rav-ashi» father teacher sageNames interpreterNames → (sageNames ↔ interpreterNames) → ¬father ∧ ¬teacher := by
  unfold practice at *
  grind

end Talmud.InterpreterNamesFather
