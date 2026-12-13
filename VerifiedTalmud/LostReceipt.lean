import VerifiedTalmud.Catalog

namespace Talmud.LostReceipt
open Catalog

/- SOURCE: Bava Batra 171b:6–7.
MODELING: For the lost note litigation compare surrender of the instrument and substitution of a receipt. Hanina bar Pappi invokes Yohanan and Resh Lakish. Only the ability to proceed on these grounds is tested. -/

def proceeds (p : Person) (note receipt : Prop) :=
  note ∨ (p = «rabbi-hanina-b-pappa1» ∧ receipt)

theorem disputed (n r : Prop) :
    (proceeds «rabbi-hanina-b-pappa1» n r ∧ ¬proceeds rav n r) ↔ ¬n ∧ r := by
  have ne : rav ≠ «rabbi-hanina-b-pappa1» := by decide
  unfold proceeds
  grind

theorem necessity (n : Prop) :
    (∀ r, proceeds «rabbi-hanina-b-pappa1» n r → proceeds «shmuel-(amora)» n r) ↔ n := by
  have ne : «shmuel-(amora)» ≠ «rabbi-hanina-b-pappa1» := by decide
  constructor
  · intro h
    have a := h True
    unfold proceeds at *
    grind
  · unfold proceeds
    grind

end Talmud.LostReceipt
