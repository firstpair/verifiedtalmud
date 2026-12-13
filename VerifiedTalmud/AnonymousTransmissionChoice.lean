import VerifiedTalmud.Catalog

namespace Talmud.AnonymousTransmissionChoice
open Catalog

/- SOURCE: Bava Kamma 61a:2–4.
MODELING: On the proposed second explanation of David's action distinguish not citing the messengers personally from preserving the ruling as received tradition. -/

def practice (p : Person) (personal : Prop) (traditional : Prop) := p=«king-david» ∧ ¬personal ∧ traditional

def channels (personal : Prop) (traditional : Prop) (transmitted : Prop) := transmitted ↔ personal ∨ traditional

theorem preservationWithoutAttribution (personal : Prop) (traditional : Prop) (transmitted : Prop) : practice «king-david» personal traditional → channels personal traditional transmitted → transmitted ∧ ¬(transmitted → personal) := by
  unfold practice channels at *
  grind

theorem recoveringTheChannel (personal : Prop) (traditional : Prop) (transmitted : Prop) : channels personal traditional transmitted → transmitted → (practice «king-david» personal traditional ↔ ¬personal) := by
  unfold practice channels at *
  grind

end Talmud.AnonymousTransmissionChoice
