import VerifiedTalmud.Catalog

namespace Talmud.GiftFeasts
open Catalog

/- SOURCE: Pesachim 49a:10.
MODELING: Compare the two reports of the classification as a mitzva. The flags can mark coincident occasions. No inference beyond the two types. -/

def heardY (p : Person) (betrothal : Prop) := p=«rabbi-yehudah-b-ilai» ∧ betrothal

def heardR (p : Person) (betrothal : Prop) (gifts : Prop) := p=«rabbi-yose-b-chalafta» ∧ (betrothal ∨ gifts)

theorem discriminatingOccasion (betrothal : Prop) (gifts : Prop) : heardR «rabbi-yose-b-chalafta» betrothal gifts ∧ ¬heardY «rabbi-yehudah-b-ilai» betrothal ↔ gifts ∧ ¬betrothal := by
  unfold heardY heardR at *
  grind

theorem concurrentOccasions (betrothal : Prop) (gifts : Prop) : (gifts → betrothal) → (heardR «rabbi-yose-b-chalafta» betrothal gifts ↔ heardY «rabbi-yehudah-b-ilai» betrothal) := by
  unfold heardY heardR at *
  grind

end Talmud.GiftFeasts
