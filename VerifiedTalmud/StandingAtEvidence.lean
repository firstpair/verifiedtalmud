import VerifiedTalmud.Catalog

namespace Talmud.StandingAtEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 4:1:9.
MODELING: Read מקבלין עדותן as receiving testimony, where English has verdict. Test both requirements at a simultaneous hearing. -/

def witnessRule (p : Person) (receiving : Prop) (witnesses : Prop) := p=«rav-huna» ∧ (receiving → witnesses)

def both (p : Person) (receiving : Prop) (witnesses : Prop) (litigants : Prop) := p=«rabbi-abahu» ∧ (receiving → witnesses ∧ litigants)

theorem additionalBreach (receiving : Prop) (witnesses : Prop) (litigants : Prop) : witnessRule «rav-huna» receiving witnesses ∧ ¬both «rabbi-abahu» receiving witnesses litigants ↔ receiving ∧ witnesses ∧ ¬litigants := by
  unfold witnessRule both at *
  grind

theorem noConverseFailure (receiving : Prop) (witnesses : Prop) (litigants : Prop) : both «rabbi-abahu» receiving witnesses litigants → witnessRule «rav-huna» receiving witnesses := by
  unfold witnessRule both at *
  grind

end Talmud.StandingAtEvidence
