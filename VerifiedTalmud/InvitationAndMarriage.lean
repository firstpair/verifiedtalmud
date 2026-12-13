import VerifiedTalmud.Catalog

namespace Talmud.InvitationAndMarriage
open Catalog

/- SOURCE: Kiddushin 29b:16.
MODELING: Separate Huna's initial reception of Hamnuna following commendation from his restriction on a later visit. Received denotes an already completed first meeting. -/

def first (p : Person) (invited : Prop) (received : Prop) := p=«rav-huna» ∧ invited ∧ received

def later (p : Person) (married : Prop) (returns : Prop) := p=«rav-huna» ∧ (returns → married)

theorem firstMeetingIsNoPrecedent (invited : Prop) (married : Prop) (received : Prop) (returns : Prop) : first «rav-huna» invited received → later «rav-huna» married returns → ¬married → ¬returns ∧ ¬(received → returns) := by
  unfold first later at *
  grind

theorem overextensionChangesTheVerdict (invited : Prop) (married : Prop) (received : Prop) (returns : Prop) : first «rav-huna» invited received → later «rav-huna» married returns → ((received ∨ returns → married) ↔ married) := by
  unfold first later at *
  grind

end Talmud.InvitationAndMarriage
