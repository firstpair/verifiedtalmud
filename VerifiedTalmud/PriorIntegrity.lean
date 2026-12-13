import VerifiedTalmud.Catalog

namespace Talmud.PriorIntegrity
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 1:7:1.
MODELING: Take the latter criterion of Shimon ben Menassia as necessary. Test the separate irreparability condition illustrated by the contrast with theft. -/

def criterion (p : Person) (previously : Prop) (departed : Prop) (damaged : Prop) := p=«rabbi-shimon-b-menasya» ∧ (damaged → previously ∧ departed)

def irreparable (damaged : Prop) (repairable : Prop) := damaged ∧ ¬repairable

theorem missingHistory (previously : Prop) (departed : Prop) (damaged : Prop) : criterion «rabbi-shimon-b-menasya» previously departed damaged → ¬previously → departed → ¬damaged := by
  unfold criterion at *
  grind

theorem irreparableCase (previously : Prop) (departed : Prop) (damaged : Prop) (repairable : Prop) : criterion «rabbi-shimon-b-menasya» previously departed damaged → irreparable damaged repairable → previously ∧ departed ∧ criterion «rabbi-shimon-b-menasya» previously departed True ∧ ¬irreparable True True := by
  unfold criterion irreparable at *
  grind

end Talmud.PriorIntegrity
