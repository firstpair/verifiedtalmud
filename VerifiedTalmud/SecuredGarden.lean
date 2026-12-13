import VerifiedTalmud.Catalog

namespace Talmud.SecuredGarden
open Catalog

/- SOURCE: Bava Kamma 57a:9–11.
MODELING: Yosef answers that the garden can be guarded even without notice to the owner. Test his proposed novelty against a rule requiring notice as well. -/

def securedGarden (p : Person) (secure : Prop) (notified : Prop) := p=«rav-yosef-b-chiyya» ∧ (secure ∧ ¬(secure ∧ notified))

theorem criterion (secure : Prop) (notified : Prop) : securedGarden «rav-yosef-b-chiyya» secure notified ↔ secure ∧ ¬notified := by
  unfold securedGarden at *
  grind

theorem consequence (secure : Prop) (notified : Prop) (h : notified) : ¬securedGarden «rav-yosef-b-chiyya» secure notified ∧ ¬securedGarden «rav-yosef-b-chiyya» (¬secure) notified := by
  unfold securedGarden at *
  grind

end Talmud.SecuredGarden
