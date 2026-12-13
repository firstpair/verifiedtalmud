import VerifiedTalmud.Catalog

namespace Talmud.TwoRenouncingResidents
open Catalog

/- SOURCE: Eruvin 70a:4–5.
MODELING: Restrict to the listed cases with two donors. The listed pairs of recipients either both joined or both did not. The listed single recipient did not join. -/

def domain (donorsJoined : Prop) (recipientsJoined : Prop) (twoRecipients : Prop) := ¬recipientsJoined ∨ twoRecipients ∧ ¬donorsJoined

def allowed (donorsJoined : Prop) (recipientsJoined : Prop) (twoRecipients : Prop) := (¬twoRecipients ∧ ¬recipientsJoined) ∨ (twoRecipients ∧ recipientsJoined ∧ ¬donorsJoined)

theorem recipientTest (donorsJoined : Prop) (recipientsJoined : Prop) (twoRecipients : Prop) : domain donorsJoined recipientsJoined twoRecipients → (¬allowed donorsJoined recipientsJoined twoRecipients ↔ twoRecipients ∧ ¬recipientsJoined) := by
  unfold domain allowed at *
  grind

theorem changingOnlyDonors (recipientsJoined : Prop) (twoRecipients : Prop) : ¬recipientsJoined → (allowed True recipientsJoined twoRecipients ↔ allowed False recipientsJoined twoRecipients) := by
  unfold allowed at *
  grind

end Talmud.TwoRenouncingResidents
