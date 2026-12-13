import VerifiedTalmud.Catalog

namespace Talmud.OdorDirection
open Catalog

/- SOURCE: Avodah Zarah 66b:3.
MODELING: Restrict to the two reciprocal cases of a barrel tested by smell. Recipient means a Jewish taster. Compare Abaye’s significance test with Rava's contrary evaluation. -/

def abayeTest (p : Person) (recipient : Prop) (foreignWine : Prop) (barred : Prop) := p=abaye ∧ (barred ↔ recipient ∧ foreignWine)

def ravaTest (p : Person) (barred : Prop) := p=rava ∧ ¬barred

theorem preciselyContestedDirection (recipient : Prop) (foreignWine : Prop) (barred : Prop) : (recipient ↔ foreignWine) → ((abayeTest abaye recipient foreignWine barred ↔ ravaTest rava barred) ↔ ¬recipient) := by
  unfold abayeTest ravaTest at *
  grind

theorem reconstructingTheCase (recipient : Prop) (foreignWine : Prop) (barred : Prop) : barred → abayeTest abaye recipient foreignWine barred ∨ ravaTest rava barred → recipient ∧ foreignWine ∧ ¬ravaTest rava barred := by
  unfold abayeTest ravaTest at *
  grind

end Talmud.OdorDirection
