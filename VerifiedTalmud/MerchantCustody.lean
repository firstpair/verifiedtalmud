import VerifiedTalmud.Catalog

namespace Talmud.MerchantCustody
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 3:8:1–2.
MODELING: For a shopkeeper’s deposit compare Meir’s householder analogy and Judah’s money-changer analogy. Carry Jeremiah’s unresolved seal question over to the latter. Tight means tied, and a sealed bundle is also tied. -/

def mayUse (p : Person) (strict tight sealedBag : Prop) :=
  p=«rabbi-yehudah-b-ilai» ∧ ¬sealedBag ∧ ¬(strict ∧ tight)

theorem settled (t s : Prop) (valid : s → t) :
    (∀ k, mayUse «rabbi-yehudah-b-ilai» k t s ∧ ¬mayUse «rabbi-meir» k t s) ↔ ¬t := by
  have n : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  constructor
  · intro h
    have a := h True
    unfold mayUse at *
    grind
  · unfold mayUse
    grind

theorem sealQuestion (t s : Prop) :
    (mayUse «rabbi-yehudah-b-ilai» False t s ∧ ¬mayUse «rabbi-yehudah-b-ilai» True t s)
    ↔ t ∧ ¬s := by
  unfold mayUse
  grind

theorem robustAgreement (t s : Prop) :
    (∀ k, mayUse «rabbi-yehudah-b-ilai» k t s ↔ mayUse «rabbi-meir» k t s) ↔ s := by
  have n : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  constructor
  · intro h
    have a := h False
    unfold mayUse at *
    grind
  · unfold mayUse
    grind

end Talmud.MerchantCustody
