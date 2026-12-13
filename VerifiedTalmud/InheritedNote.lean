import VerifiedTalmud.Catalog

namespace Talmud.InheritedNote
open Catalog

/- SOURCE: Shevuot 47a:6.
MODELING: Test Pappa's explanation of the heirs' collection rule. Outside the debtor-heir case assume the children's oath cannot be stricter than their father's. Heirs indicates the paying side. -/

def reading (p : Person) (heirs : Prop) (childrenOath : Prop) := p=«rav-pappa» ∧ (heirs → childrenOath)

def privilege (heirs : Prop) (fatherOath : Prop) (childrenOath : Prop) := ¬heirs → (childrenOath → fatherOath)

theorem whoIsPaying (heirs : Prop) (fatherOath : Prop) (childrenOath : Prop) : privilege heirs fatherOath childrenOath → childrenOath → ¬fatherOath → heirs := by
  unfold privilege at *
  grind

theorem whenTheDistinctionDisappears (fatherOath : Prop) (childrenOath : Prop) : fatherOath → childrenOath → reading «rav-pappa» True childrenOath ∧ reading «rav-pappa» False childrenOath ∧ privilege False fatherOath childrenOath := by
  unfold reading privilege at *
  grind

end Talmud.InheritedNote
