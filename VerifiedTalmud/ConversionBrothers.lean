import VerifiedTalmud.Catalog

namespace Talmud.ConversionBrothers
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 11:2:1.
MODELING: Use the explicit limiting example of the two brothers. Born and conceived denote the respective events after conversion. Test two proposed sufficiency rules against this case alone. -/

def caseFacts (firstConceived : Prop) (firstBorn : Prop) (secondConceived : Prop) (secondBorn : Prop) (levirate : Prop) (releaseDuty : Prop) := ¬firstConceived ∧ firstBorn ∧ secondConceived ∧ secondBorn ∧ ¬levirate ∧ ¬releaseDuty

def birthTest (firstBorn : Prop) (secondBorn : Prop) (levirate : Prop) (releaseDuty : Prop) := firstBorn ∧ secondBorn → levirate ∨ releaseDuty

def conceptionTest (firstConceived : Prop) (secondConceived : Prop) (levirate : Prop) (releaseDuty : Prop) := firstConceived ∧ secondConceived → levirate ∨ releaseDuty

theorem insufficientCondition (firstConceived : Prop) (firstBorn : Prop) (secondConceived : Prop) (secondBorn : Prop) (levirate : Prop) (releaseDuty : Prop) : caseFacts firstConceived firstBorn secondConceived secondBorn levirate releaseDuty → ¬birthTest firstBorn secondBorn levirate releaseDuty := by
  unfold caseFacts birthTest at *
  grind

theorem boundaryOfCounterexample (firstConceived : Prop) (firstBorn : Prop) (secondConceived : Prop) (secondBorn : Prop) (levirate : Prop) (releaseDuty : Prop) : caseFacts firstConceived firstBorn secondConceived secondBorn levirate releaseDuty → conceptionTest firstConceived secondConceived levirate releaseDuty ∧ ¬conceptionTest True True levirate releaseDuty := by
  unfold caseFacts conceptionTest at *
  grind

end Talmud.ConversionBrothers
